"""Immutable input pins, command-local byte reads and process/write confinement."""
import contextvars
from contextlib import ExitStack, contextmanager
from decimal import Decimal
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys


class IntegrityError(ValueError):
    pass


def require(predicate, message):
    if not predicate:
        raise IntegrityError(message)


def canonical_path(value):
    require(isinstance(value, str) and value.startswith('/') and not value.startswith('//')
            and str(Path(value)) == value and '..' not in Path(value).parts,
            'Expected canonical absolute path')
    return Path(value)


def valid_pin(item):
    require(type(item) is dict and set(item) == {'path','bytes','sha256'}, 'Malformed pin fields')
    canonical_path(item['path'])
    require(type(item['bytes']) is int and item['bytes'] >= 0 and isinstance(item['sha256'],str)
            and re.fullmatch('[0-9a-f]{64}',item['sha256']), 'Malformed byte count/digest')
    return item


def strict_json(raw):
    def pairs(rows):
        out = {}
        for key, value in rows:
            require(key not in out, 'Duplicate JSON key')
            out[key] = value
        return out
    def reject(token):
        raise IntegrityError('Nonfinite literal ' + token)
    def finite(token):
        value = float(token)
        require(math.isfinite(value), "Nonfinite number " + token)
        return value
    def integer(token):
        # Decimal construction is exact and independent of the interpreter's
        # decimal-string conversion digit cap. Return an ordinary Python int.
        return int(token) if len(token)<640 else int(Decimal(token))
    return json.loads(raw, object_pairs_hook=pairs, parse_int=integer,parse_float=finite, parse_constant=reject)


@contextmanager
def _input_parent(path):
    directory = os.open('/', os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in path.parts[1:-1]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
            os.close(directory)
            directory = child
        yield directory
    finally:
        os.close(directory)


def _regular_input(directory, name):
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    try:
        require(stat.S_ISREG(os.fstat(fd).st_mode), 'Expected regular input')
        return os.fdopen(fd, 'rb')
    except BaseException:
        os.close(fd)
        raise


def checked_open(path):
    path = canonical_path(str(path))
    with _input_parent(path) as directory:
        return _regular_input(directory,path.name)


def pin_file(path):
    with checked_open(path) as f:
        digest = hashlib.file_digest(f,'sha256').hexdigest()
        size = os.fstat(f.fileno()).st_size
    return dict(path=str(path),bytes=size,sha256=digest)


class Reader:
    def __init__(self):
        self.expected = {}

    def expect(self,item):
        valid_pin(item)
        require(self.expected.setdefault(item['path'],item)==item,'Conflicting pin')
        return item

    def raw(self,item,*,single_link_certificate=False):
        self.expect(item)
        with checked_open(item['path']) as f:
            if single_link_certificate:
                require(os.fstat(f.fileno()).st_nlink==1,'Expected independent certificate inode')
            raw = f.read()
        require(len(raw)==item['bytes'] and hashlib.sha256(raw).hexdigest()==item['sha256'],
                'Pinned bytes differ: '+item['path'])
        return raw

    def read(self,item):
        return strict_json(self.raw(item))

    def read_certificate(self,item):
        return strict_json(self.raw(item,single_link_certificate=True))

    def check(self,item):
        self.expect(item)
        require(pin_file(item['path'])==item,'Byte readback differs: '+item['path'])
        return item


def unique(rows):
    by_path = {}
    for row in rows:
        valid_pin(row)
        require(by_path.setdefault(row['path'],row)==row, 'Conflicting physical pin')
    return [by_path[k] for k in sorted(by_path)]


def map_summary(rows):
    digest = hashlib.sha256()
    ordered = unique(rows)
    for row in ordered:
        digest.update(json.dumps(row,sort_keys=True,separators=(',',':')).encode()+b'\n')
    return {'files':len(ordered),'bytes':sum(x['bytes'] for x in ordered),'map_sha256':digest.hexdigest()}


def require_map(rows,expected):
    require(map_summary(rows)==expected,'Physical map count/bytes/hash mismatch')


def exact_tree(root, files, empty=()):
    root = canonical_path(str(root))
    expected = set(map(Path,files))
    directories = {root, *(root/name for name in empty)}
    for item in expected | directories.copy():
        require(item.is_relative_to(root),'Namespace transplant')
        directories.update(p for p in item.parents if p.is_relative_to(root))
    require(root.resolve(strict=True)==root,'Namespace root symlink')
    actual, dirs = set(), set()
    def fail(error):
        raise error
    for directory, children, names in os.walk(root,followlinks=False,onerror=fail):
        directory=Path(directory)
        dirs.add(directory)
        for name in children:
            require(stat.S_ISDIR((directory/name).lstat().st_mode),'Unexpected directory link')
        for name in names:
            item=directory/name
            st=item.lstat()
            require(stat.S_ISREG(st.st_mode) and st.st_nlink==1,'Non-independent file in namespace')
            actual.add(item)
    require(actual==expected and dirs==directories,'Namespace differs: '+str(root))


_depth = contextvars.ContextVar('readonly_validation_depth', default=0)
def _audit(event,args):
    if not _depth.get():
        return
    if event=='open':
        _,mode,flags=args
        if (mode and any(c in mode for c in 'wax+')) or flags & (os.O_CREAT|os.O_TRUNC|os.O_APPEND|os.O_WRONLY|os.O_RDWR):
            raise IntegrityError('Read-only parent reader')
    elif (event.startswith(('os.exec','os.spawn','os.posix_spawn','subprocess.','os.fork','shutil.'))
          or event in {'os.system','os.mkdir','os.rmdir','os.remove','os.rename','os.link','os.symlink',
                       'os.chown','os.chmod','os.truncate','os.utime','os.setxattr','os.removexattr','os.chdir'}):
        raise IntegrityError('Read-only parent reader: '+event)
sys.addaudithook(_audit)


class ReadOnlyGuard:
    def __enter__(self):
        self.token = _depth.set(_depth.get()+1)
        return self
    def __exit__(self,*exc):
        _depth.reset(self.token)


# Cold transport. The bound controller root is also the boundary for the one mkdir
# that reserves the family. No subsequent epoch needs a seed write capability.
_SEED_ROOT = Path(__file__).resolve().parent
_seed_write_root = contextvars.ContextVar('seed_write_root', default=None)
_epoch_spawn = contextvars.ContextVar('authorized_epoch_subprocess', default=None)
_seed_syscall = contextvars.ContextVar('seed_internal_syscall', default=None)
_INSTALLED_ROOT = _SEED_ROOT.stat(follow_symlinks=False)
_DIRECTORY_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
_SEED_EMPTY = ('batches', 'home', 'tmp')


def _output_path(root, value):
    require(isinstance(value, (str, os.PathLike)), 'Absolute write pathname required')
    path = canonical_path(os.fspath(value))
    require(path.is_relative_to(root) and path.resolve() == path, 'Outside canonical seed namespace')
    return path


def _seed_audit(event, args):
    root = _seed_write_root.get()
    if root is None:
        return
    if event == 'open':
        path, mode, flags = args
        if flags & (os.O_CREAT | os.O_TRUNC | os.O_APPEND | os.O_WRONLY | os.O_RDWR) or (mode and any(c in mode for c in 'wax+')):
            # CPython omits dir_fd from its open event. Only our component-only
            # exclusive openat or wrapping its returned fd may write.
            token = _seed_syscall.get()
            if isinstance(path, int):
                require(token == ('fdopen',path), 'Unregistered seed output descriptor')
            else:
                require(token == ('create',path) and flags & os.O_CREAT and flags & os.O_EXCL
                        and flags & os.O_NOFOLLOW, 'Unregistered file creation during seed')
    elif event == 'os.mkdir':
        require(_seed_syscall.get() == ('mkdir',args[0],args[2]), 'Unregistered directory creation during seed')
    elif event == 'subprocess.Popen' and _epoch_spawn.get() is not None:
        require(args == _epoch_spawn.get(), 'Different executable/argv/cwd/environment')
    elif (event.startswith(('subprocess.', 'os.exec', 'os.spawn', 'os.posix_spawn', 'os.fork', 'shutil.'))
          or event in {'os.system','os.remove','os.rmdir','os.rename','os.link','os.symlink','os.chmod',
                       'os.chown','os.truncate','os.utime','os.setxattr','os.removexattr','os.chdir','os.mknod'}):
        raise IntegrityError('Operation forbidden during cold seed: '+event)


sys.addaudithook(_seed_audit)


_process_mode = contextvars.ContextVar('public_process_guard', default=None)

def _process_audit(event, args):
    mode = _process_mode.get()
    if mode is None:
        return
    if event == 'subprocess.Popen' and mode == 'run' and _epoch_spawn.get() == args:
        # The seed/epoch writer hook has checked the same invocation. Consume
        # this permission in the audit event, before the actual syscall.
        _epoch_spawn.set(None)
        return
    if event.startswith(('subprocess.', 'os.exec', 'os.spawn', 'os.posix_spawn', 'os.fork')) or event == 'os.system':
        raise IntegrityError('Process forbidden by public command guard: '+event)

sys.addaudithook(_process_audit)


@contextmanager
def ProcessGuard(command):
    outer = _process_mode.get()
    require(outer is None or outer == command, 'Cannot widen process guard')
    token = _process_mode.set(command)
    try:
        yield
    finally:
        _process_mode.reset(token)


class SeedWriteGuard:
    def __init__(self, root):
        self.root = _output_path(_SEED_ROOT, root)

    def __enter__(self):
        outer = _seed_write_root.get()
        require(outer is None or self.root.is_relative_to(outer), 'Cannot widen seed write scope')
        self.token = _seed_write_root.set(self.root)
        return self

    def __exit__(self, *exc):
        _seed_write_root.reset(self.token)


def _family_path(family):
    family = _output_path(_SEED_ROOT, family)
    require(family == _SEED_ROOT/'families/main', 'Expected exact independent family path')
    return family


def require_copy_budget(copy_bytes, free):
    require(type(copy_bytes) is int and copy_bytes >= 0 and type(free) is int
            and free >= copy_bytes + 2*1024**3, 'Insufficient cold copy bytes plus 2 GiB reserve')


def plan_seed(cert: dict, family: Path) -> dict:
    from generic_parent import (FALSE_FLAGS, SHAPE, barrier_union, expand_parent_G, module_path,
                                same_bytes)
    family = _family_path(family)
    parent_rows = expand_parent_G(cert)
    require(cert['verified_parent_formal_acceptance'] is True and cert['formal_acceptance'] is False
            and all(cert[k] is False for k in FALSE_FLAGS) and cert['active_failed_releases'] == [],
            'Unverified or out-of-scope parent')
    catalog, sources = cert['project_closure'], cert['project_sources']
    graph = Reader().read(cert['graph'])
    entries = graph['entries']
    order = graph['topological_order']
    require(len(catalog) == 1643 and SHAPE in catalog and len(entries) == len(order) == 334
            and set(entries) == set(order) and len(sources) == 1833 and set(sources) == set(catalog) | set(entries)
            and len(cert['native_artifacts']) == 555 and len(cert['raw_inputs']) == 2, 'Invalid fixed seed domains')
    before_shape = {n:row for n,row in catalog.items() if n != SHAPE}
    barriers = cert['all_mode_barriers']
    require(barrier_union(barriers[:-1], before_shape, cert['original_B1_mode_records']) == barriers,
            'Inherited completion barriers differ')
    b1 = canonical_path(cert['authority']['b1_family']['path']).parent
    old_objects = b1/'objects'
    lean_parts = cert['lean_path'].split(':')
    require(canonical_path(lean_parts[0]) == old_objects, 'Wrong predecessor object root')
    for tail in lean_parts[1:]:
        canonical_path(tail)
    by_path = {row['path']:row for row in parent_rows}
    copies, targets = [], set()

    def plan(logical, target, role):
        valid_pin(logical)
        require(by_path.get(logical['path']) == logical and not Path(logical['path']).is_relative_to(family),
                'Transport input missing from physical parent')
        name = str(target)
        require(target.is_relative_to(family) and name not in targets, 'Duplicate or foreign seed target')
        targets.add(name)
        physical = {**logical, 'path':name}
        copies.append(dict(logical=logical, physical=physical, role=role))
        return physical

    project, base, restore = {}, {}, {}
    for owner, item in sorted(sources.items()):
        if owner in entries:
            require(same_bytes(entries[owner]['source'], item), 'Graph source transport changed')
        require(item['path'] == str(module_path(b1,'project',owner,'.lean')), 'Source path transplant')
        project[owner] = plan(item, module_path(family,'project',owner,'.lean'), 'project-source')
    for owner, entry in sorted(catalog.items()):
        logical = entry['selected_object']
        require(entry['source'] == sources[owner] and logical['path'] == str(module_path(b1,'objects',owner,'.olean')),
                'Accepted source or object transplant')
        obj = plan(logical, module_path(family,'objects',owner,'.olean'), 'accepted-object')
        restore[owner] = plan(logical, module_path(family,'restore-parent',owner,'.olean'), 'accepted-object-restore')
        base[owner] = {**entry, 'source':project[owner], 'selected_object':obj, 'original_accepted_entry':entry}

    declarations = cert['external_modules']
    require(type(declarations) is list and all(type(name) is str for name in declarations),
            'Expected external module names')
    external = set(declarations)
    native = []
    for item in cert['native_artifacts']:
        relative = canonical_path(item['path']).relative_to(old_objects)
        require(relative.parts, 'Expected native artifact beneath predecessor objects')
        if relative.name.endswith('.olean'):
            components = (*relative.parts[:-1], relative.name.removesuffix('.olean'))
            owner = '.'.join(components)
            require(all(part and '.' not in part for part in components)
                    and owner in external and owner not in sources and owner not in catalog,
                    'Ordinary native object requires its exact external module')
        native.append(plan(item, family/'objects'/relative, 'native'))
    raws = [plan(item, family/'raw'/Path(item['path']).name, 'raw') for item in cert['raw_inputs']]
    # The predecessor already transported the original qualification evidence.
    # Preserve its physical pin as well as the new copy. Only this evidence and
    # the sealed B1 stage are copied; the rest of the old physical G is read in place.
    stage = canonical_path(cert['authority']['b1_batch']['path']).parent
    require(stage == b1/'batches/shapeArraysB1', 'B1 evidence stage transplant')
    for item in parent_rows:
        p = Path(item['path'])
        if p.is_relative_to(b1/'evidence') or p.is_relative_to(stage):
            plan(item, family/'evidence/b1'/p.relative_to(b1), 'original-evidence')
    return dict(copies=copies, copy_upper_bytes=sum(row['logical']['bytes'] for row in copies),
                project_sources=project, base_catalog=base, restore_parent_objects=restore,
                raw_copies=raws, native_artifacts=native, lean_path=':'.join([str(family/'objects'), *lean_parts[1:]]))


def baseline_union(cert: dict, copies: list, controls: list) -> list:
    from generic_parent import expand_parent_G, pin_refs, same_bytes
    rows = expand_parent_G(cert)
    # These records retain their own physical anchors even when duplicated
    # inside large manifests. The parent map and new control pins never alias by SHA.
    for key in ('authority','input_contract','accepted_context','accepted_seal','accepted_parent','qualified_parent',
                'graph','revision_report','environment_lock','runtime','raw_inputs','original_B1_mode_records',
                'historical_failed_evidence','all_mode_barriers'):
        rows.extend(pin_refs(cert[key]))
    for row in copies:
        require(same_bytes(row['logical'], row['physical']) and row['logical']['path'] != row['physical']['path'],
                'Invalid same-byte copy identity')
        rows.extend((row['logical'], row['physical']))
    return unique([*rows, *controls])


def validate_seed_namespace(family: Path, copy_map: list, metadata: list) -> None:
    family = _family_path(family)
    files = [valid_pin(row['physical'])['path'] for row in copy_map]
    files.extend(valid_pin(item)['path'] for item in metadata)
    require(len(files) == len(set(files)), 'Duplicate seed namespace path')
    exact_tree(family, files, _SEED_EMPTY)


@contextmanager
def _allow_seed_syscall(identity):
    token = _seed_syscall.set(identity)
    try:
        yield
    finally:
        _seed_syscall.reset(token)


class _SeedWriter:
    """Retain the directory identities that authorized reservation and each child."""
    def __init__(self, close, family):
        self.family = family
        self.close = close
        self.dirs = {}
        self._hold(Path('/'), os.open('/', _DIRECTORY_FLAGS))
        for path in [*reversed(_SEED_ROOT.parents), _SEED_ROOT][1:]:
            self._open_dir(path)
        require(os.path.samestat(os.fstat(self.dirs[_SEED_ROOT]), _INSTALLED_ROOT),
                'Installed seed root changed')

    def _hold(self, path, fd):
        self.close.callback(os.close, fd)
        self.dirs[path] = fd
        return fd

    def _open_dir(self, path, *, new_output=False):
        fd = os.open(path.name, _DIRECTORY_FLAGS, dir_fd=self.dirs[path.parent])
        if new_output:
            # Inspect the actual open directory before registering it as writable.
            try:
                state = os.fstat(fd)
                require(state.st_uid == os.geteuid() and stat.S_IMODE(state.st_mode) == 0o700,
                        'Expected private seed directory owned by the worker: '+str(path))
                with os.scandir(fd) as entries:
                    require(next(entries, None) is None, 'Nonempty seed directory at first open: '+str(path))
            except BaseException:
                os.close(fd)
                raise
        return self._hold(path, fd)

    def attached(self, path):
        # No name from this observation will be re-resolved in an absolute
        # mutating syscall. Each actual mutation uses its retained parent fd.
        for child in [*reversed(path.parents), path][1:]:
            current = os.stat(child.name, dir_fd=self.dirs[child.parent], follow_symlinks=False)
            require(os.path.samestat(current, os.fstat(self.dirs[child])),
                    'Seed directory identity changed: '+str(child))
        return self.dirs[path]

    def _mkdir(self, path, *, allow_existing=False):
        parent_fd = self.attached(path.parent)
        try:
            with _allow_seed_syscall(('mkdir',path.name,parent_fd)):
                os.mkdir(path.name, mode=0o700, dir_fd=parent_fd)
        except FileExistsError:
            if not allow_existing:
                raise
        fd = self._open_dir(path, new_output=True)
        self.attached(path)
        if path != self.family:
            os.fsync(parent_fd)
        return fd

    def reserve(self):
        import fcntl
        self._mkdir(self.family.parent, allow_existing=True)
        fd = self._mkdir(self.family)  # only the mkdir winner may bind and lock
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        self.attached(self.family)

    def directory(self, path):
        require(path.is_relative_to(self.family) and '..' not in path.parts, 'Outside reserved seed')
        if path not in self.dirs:
            self.directory(path.parent)
            self._mkdir(path)
        return self.attached(path)

    def output(self, path):
        path = canonical_path(str(path))
        parent_fd = self.directory(path.parent)
        flags = os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW | os.O_NONBLOCK
        with _allow_seed_syscall(('create',path.name)):
            fd = os.open(path.name, flags, 0o600, dir_fd=parent_fd)
        try:
            with _allow_seed_syscall(('fdopen',fd)):
                return os.fdopen(fd, 'wb')
        except BaseException:
            os.close(fd)
            raise

    def sync(self):
        for path in reversed(self.dirs):
            if path.is_relative_to(self.family):
                os.fsync(self.attached(path))


def _actual_seed_pin(stream, path, destination=None, *, copy_limit=None):
    digest = hashlib.sha256()
    total = 0
    for chunk in iter(lambda: stream.read(1024**2), b''):
        total += len(chunk)
        digest.update(chunk)
        if destination is not None:
            require(copy_limit is not None and total <= copy_limit, 'Seed source exceeds charged bytes: '+str(path))
            destination.write(chunk)
    return dict(path=str(path), bytes=total, sha256=digest.hexdigest())


# Frozen original G rows from the root metadata audit, SHA-256
# 9460dd9250ce27eccb554cd2f6d14702044e68eb9511ebe4282b2dd1b4d27dcf.
# Each row fixes every literal readlink target and the last regular file's bytes.
_RUNTIME_LIB = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/lib')
_RUNTIME_LINKS = {
    'libLLVM-22.so': (('libLLVM.so.22.1',), 77258216,
        '5145af96bc961289f6dff7efc0dc7f75cbc4b91634aa3b5d517749dce5f3f300'),
    'libLLVM.so': (('libLLVM.so.22.1',), 77258216,
        '5145af96bc961289f6dff7efc0dc7f75cbc4b91634aa3b5d517749dce5f3f300'),
    'libatomic.so': (('libatomic.so.1.2.0',), 26416,
        'b2d3f7d9ebf9a0d5dc9caedcb33a43f6ac1b33221ada1f029147d8a66db43c09'),
    'libatomic.so.1': (('libatomic.so.1.2.0',), 26416,
        'b2d3f7d9ebf9a0d5dc9caedcb33a43f6ac1b33221ada1f029147d8a66db43c09'),
    'libc++.so.1': (('libc++.so.1.0',), 1337744,
        '0ec88ab403524f6c3bc3d9029772b97d9af08837267a2973bf6b24fa79119704'),
    'libc++abi.so': (('libc++abi.so.1', 'libc++abi.so.1.0'), 408152,
        '3cb42a1a34f48dd20da4aa7559e634ca2eaeab6b019869fd060f90128ae3cb8b'),
    'libc++abi.so.1': (('libc++abi.so.1.0',), 408152,
        '3cb42a1a34f48dd20da4aa7559e634ca2eaeab6b019869fd060f90128ae3cb8b'),
    'libclang-cpp.so': (('libclang-cpp.so.22.1',), 65075176,
        'e11640dbbd29d2abebcdb62f8e90e8a965d7276df914e3cdcfd5263f427208eb'),
    'libunwind.so': (('libunwind.so.1', 'libunwind.so.1.0'), 69928,
        'c54929622b0991b21088050bf3f23d6756d3d2e082acd293b0e788ddc901da72'),
    'libunwind.so.1': (('libunwind.so.1.0',), 69928,
        'c54929622b0991b21088050bf3f23d6756d3d2e082acd293b0e788ddc901da72'),
    'libz.so': (('libz.so.1.2.11',), 100640,
        'd0aeafffcfe309a107a857dfa1f9afd0db90796d32c2b735a3959eccb317f5b4'),
    'libz.so.1': (('libz.so.1.2.11',), 100640,
        'd0aeafffcfe309a107a857dfa1f9afd0db90796d32c2b735a3959eccb317f5b4'),
}


def _observed_G_pin(item):
    path = canonical_path(item['path'])
    if path.parent != _RUNTIME_LIB or path.name not in _RUNTIME_LINKS:
        with checked_open(path) as stream:
            return _actual_seed_pin(stream, item['path'])
    chain, size, sha = _RUNTIME_LINKS[path.name]
    require(item == dict(path=str(path), bytes=size, sha256=sha), 'Wrong registered runtime alias pin')
    # All components are literal names from the locked table. Never use a name
    # returned by the filesystem as an open path. Keep one no-follow directory fd.
    with _input_parent(path) as directory:
        leaf = path.name
        for expected in chain:
            require(os.readlink(leaf, dir_fd=directory) == expected, 'Original runtime link changed: '+leaf)
            leaf = expected
        with _regular_input(directory, leaf) as stream:
            return _actual_seed_pin(stream, item['path'])


def _checked_G_pin(item):
    actual = _observed_G_pin(item)
    require(actual == item, 'Physical G byte mismatch: '+item['path'])
    return actual


def _seed_check(item):
    with checked_open(item['path']) as src:
        actual = _actual_seed_pin(src, item['path'])
    require(actual == item, 'Seed byte readback mismatch: '+item['path'])
    return actual


def _copy_seed_row(writer, row):
    src, dst = row['logical'], row['physical']
    path = Path(dst['path'])
    with checked_open(src['path']) as source, writer.output(path) as out:
        original, new = os.fstat(source.fileno()), os.fstat(out.fileno())
        require(new.st_nlink == 1 and not os.path.samestat(original, new), 'Seed copy needs an independent inode')
        require(_actual_seed_pin(source, src['path'], out, copy_limit=src['bytes']) == src, 'Seed source changed: '+src['path'])
        out.flush()
        os.fsync(out.fileno())
    _seed_check(dst)
    return {**row, 'original_identity_preserved':True, 'independent_inode':True}


def _seed_json(writer, path, value):
    raw = (json.dumps(value, ensure_ascii=False, allow_nan=False, separators=(',',':'))+'\n').encode()
    expected = dict(path=str(path), bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())
    with writer.output(path) as out:
        out.write(raw)
        out.flush()
        os.fsync(out.fileno())
    return _seed_check(expected)


def _finish_seed(family, cert, certificate_pin, controls, layout, revalidation, writer):
    import time
    from generic_parent import FALSE_FLAGS, GENERIC_PROTOCOL
    start = time.monotonic()
    copies = [_copy_seed_row(writer, row) for row in layout['copies']]
    require(all(row == {**planned, 'original_identity_preserved':True, 'independent_inode':True}
                for planned, row in zip(layout['copies'], copies, strict=True)), 'Actual copy map differs from plan')
    for part in _SEED_EMPTY:
        writer.directory(family/part)
    scope = dict(protocol=GENERIC_PROTOCOL, formal_acceptance=False, **dict.fromkeys(FALSE_FLAGS, False))
    lineage = dict(certificate=certificate_pin, accepted_context=cert['accepted_context'], accepted_seal=cert['accepted_seal'],
                   original_accepted_parent=cert['accepted_parent'], qualified_parent=cert['qualified_parent'])
    base = _seed_json(writer, family/'BASE_CONTEXT.json',
                      dict(schema='cell06_generic_copied1643_base_v1', **scope, **lineage, verified_parent_formal_acceptance=True,
                           project_closure=layout['base_catalog'], native_artifacts=layout['native_artifacts'],
                           runtime=cert['runtime'], environment=cert['environment'], environment_lock=cert['environment_lock'],
                           lean_path=layout['lean_path'], external_modules=cert['external_modules']))
    transport = _seed_json(writer, family/'TRANSPORT.json',
                           dict(schema='cell06_generic_cold_transport_v1', **scope, **lineage, rows=copies,
                                original_identities_unchanged=True, copy_upper_bytes=layout['copy_upper_bytes']))
    barriers = _seed_json(writer, family/'ALL_MODE_BARRIERS.json', cert['all_mode_barriers'])
    failures = _seed_json(writer, family/'HISTORICAL_FAILED_EVIDENCE.json', cert['historical_failed_evidence'])
    early = [base, transport, barriers, failures]
    baseline = _seed_json(writer, family/'BASE_GLOBAL_INPUTS.json', baseline_union(cert, copies, [certificate_pin, *controls, *early]))
    metadata = [*early, baseline]
    validate_seed_namespace(family, copies, metadata)
    cold_start = time.monotonic()
    cold_domain = unique([*Reader().read(baseline), baseline])
    actual = [_checked_G_pin(item) for item in cold_domain]
    actual_by_path = {item['path']:item for item in actual}
    actual_copies = [actual_by_path[row['physical']['path']] for row in copies]
    cold = _seed_json(writer, family/'COLD_READBACK.json',
                      dict(schema='cell06_generic_cold_baseline_readback_v1', **scope, family_root=str(family),
                           baseline=baseline, cold_domain='BASE_GLOBAL_INPUTS entries plus BASE_GLOBAL_INPUTS.json',
                           **map_summary(actual), checked_copy_map=map_summary(actual_copies), actual_matched=True, pre_anchor_namespace_closed=True,
                           copy_upper_bytes=layout['copy_upper_bytes'], copy_and_metadata_seconds=cold_start-start,
                           cold_seconds=time.monotonic()-cold_start))
    fp = _seed_json(writer, family/'FAMILY.json', dict(
        schema='cell06_generic_independent_family_v1', **scope, **lineage, family_root=str(family), base_context=base,
        base_catalog=layout['base_catalog'], project_sources=layout['project_sources'],
        project_files=sorted(p['path'] for p in layout['project_sources'].values()),
        restore_parent_objects=layout['restore_parent_objects'], native_artifacts=layout['native_artifacts'],
        raw_copies=layout['raw_copies'], runtime=cert['runtime'], environment=cert['environment'],
        environment_lock=cert['environment_lock'], external_modules=cert['external_modules'], lean_path=layout['lean_path'],
        graph=cert['graph'], source_revision_manifest=cert['revision_report'], source_mappings=cert['source_mappings'],
        certificate_revalidation=revalidation, transport=transport, copy_map=copies, base_global_inputs=baseline, cold_readback=cold, code_pins=controls,
        all_mode_barriers=cert['all_mode_barriers'], all_mode_barriers_manifest=barriers,
        historical_failed_evidence=cert['historical_failed_evidence'], historical_failed_evidence_manifest=failures,
        active_failed_releases=[], normal_search_roots=cert['normal_search_roots'],
        authority_D_anchors=unique([*cert['authority_D_anchors'], certificate_pin, *early]),
        maximum_batch_size=8, concurrency=1, rss_gib=12, wall_seconds=2400,
        outer_limits=dict(memory_mb=13107,timeout_seconds=3600,cpu_threads=1)))
    metadata.extend((cold, fp))
    validate_seed_namespace(family, copies, metadata)
    for item in [*(row['physical'] for row in copies), *metadata]:
        _seed_check(item)
    writer.sync()
    validate_seed_namespace(family, copies, metadata)
    return fp


def _seed_verified(family, certificate_pin, cert, controls, *, revalidation=None):
    import shutil
    family = _family_path(family)
    require(not os.path.lexists(family), 'Cold family already reserved')
    controls = unique(controls)
    require(controls and not any(Path(p['path']).is_relative_to(family) for p in [certificate_pin,*controls]),
            'Independent immutable control inputs required')
    layout = plan_seed(cert, family)
    require_copy_budget(layout['copy_upper_bytes'], shutil.disk_usage(family.parent if family.parent.exists() else _SEED_ROOT).free)
    with SeedWriteGuard(family.parent), ExitStack() as close:
        writer = _SeedWriter(close, family)
        writer.reserve()
        with SeedWriteGuard(family):
            try:
                os.fsync(writer.attached(family.parent))
                result = _finish_seed(family, cert, certificate_pin, controls, layout, revalidation, writer)
                os.fsync(writer.attached(family))
                return result
            except Exception as exc:
                # Fail closed if the reservation has moved. Never place a marker
                # in a substitute tree, even if it has the expected absolute name.
                writer.attached(family)
                try:
                    _seed_json(writer, family/'INTEGRITY_FAILED.json',
                               dict(reason='Cold seed integrity failure', detail=str(exc), formal_acceptance=False))
                except FileExistsError:
                    pass
                os.fsync(writer.attached(family))
                raise


def _require_same_certificate(stored, current):
    # Python value equality alone identifies true with 1 and false with 0.
    # Preserve numeric types and the existing parser's accepted number domain.
    def equal(a, b):
        if type(a) is not type(b):
            return False
        if isinstance(a, dict):
            return a.keys() == b.keys() and all(equal(value, b[k]) for k,value in a.items())
        if isinstance(a, list):
            return len(a) == len(b) and all(equal(x, y) for x,y in zip(a,b))
        return a == b
    require(equal(stored, current), 'Stored certificate differs from fresh read-only B1 qualification')


def seed_family(family: Path, certificate_pin: dict, loader, controls: list) -> dict:
    """Requires an exclusive cooperative writer throughout the production command.

    Before starting, the operator must verify that the existing manager runs one
    active job, no other workspace writer is active, and prior tasks left no
    descendants. If exclusivity cannot be established, hold the production job.
    mkdir and the first directory open are separate. A same-UID replacement by
    another empty private directory is indistinguishable using this interface.
    Neither the initial checks nor the lock isolates against a hostile renamer.
    """
    import resource
    import time
    family = _family_path(family)
    require(not os.path.lexists(family), 'Cold family already reserved')
    with ReadOnlyGuard():
        cert = Reader().read_certificate(certificate_pin)
        parent = loader.load('generic_parent')
        require(cert.get('schema') == parent.CERT_SCHEMA and cert.get('protocol') == parent.GENERIC_PROTOCOL
                and cert.get('input_contract') == parent.INPUT, 'Wrong pinned production certificate identity')
        registered = unique(controls)
        require(all(p in registered for p in loader.pins.values()), 'Missing locked source in seed controls')
        before = resource.getrusage(resource.RUSAGE_SELF)
        start = time.monotonic()
        current = parent.collect_b1_parent(parent.INPUT, loader)
        _require_same_certificate(cert, current)
        after = resource.getrusage(resource.RUSAGE_SELF)
        revalidation = dict(collector_calls=1, source_certificate=certificate_pin, input_contract=parent.INPUT,
                            reconstruction_and_comparison_seconds=time.monotonic()-start,
                            max_process_rss_kib_before=before.ru_maxrss, max_process_rss_kib_after=after.ru_maxrss,
                            input_block_operations=after.ru_inblock-before.ru_inblock, executor_calls=0)
    return _seed_verified(family, certificate_pin, cert, registered, revalidation=revalidation)
