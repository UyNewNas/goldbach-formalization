"""Private source namespace. Delegated import requires both precursor module locks."""
import builtins
import hashlib
import json
import os
import stat
from pathlib import Path
import sys
import types

R2 = frozenset(('revision4_collect','revision4_core','revision4_loader','revision4_transport',
                'evidence','templates','controller','checkpoint'))
LEGACY = R2 | {'shape_common','shape_source_loader','shape_parent','shape_engine'}
GENERIC = frozenset(('generic_source_loader','generic_common','generic_parent','generic_engine'))


def _read(item):
    path=Path(item['path'])
    if not path.is_absolute() or str(path)!=item['path'] or str(path).startswith('//') or '..' in path.parts:
        raise ValueError('Invalid canonical source path')
    flags=os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW
    directory=os.open('/',flags)
    try:
        for part in path.parts[1:-1]:
            child=os.open(part,flags,dir_fd=directory)
            os.close(directory)
            directory=child
        fd=os.open(path.name,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK,dir_fd=directory)
        with os.fdopen(fd,'rb') as stream:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise ValueError('Expected regular source input')
            raw=stream.read()
    finally:
        os.close(directory)
    if type(item['bytes']) is not int or len(raw)!=item['bytes'] or hashlib.sha256(raw).hexdigest()!=item['sha256']:
        raise ValueError('Source byte identity changed')
    return raw


class SourceLoader:
    def __init__(self,pins):
        names=set(pins)
        if not LEGACY <= names <= LEGACY | GENERIC:
            raise ValueError('Unrecognized or incomplete local source namespace')
        root=Path(__file__).resolve().parent
        for name in names & GENERIC:
            if pins[name]['path']!=str(root/(name+'.py')):
                raise ValueError('Generic source must use its own canonical module path')
        self.pins = {name:dict(item) for name,item in pins.items()}
        self.loaded = {}
        self.loading = set()
        self.executed = []
        self.codes = {}
        self.bound = None

    def bind_predecessors(self,b1,r2):
        bmods, rmods = b1['modules'], r2['modules']
        if set(bmods)!=LEGACY or set(rmods)!=R2 or any(bmods[n]!=rmods[n] for n in R2):
            raise ValueError('Incomplete or inconsistent B1/R2 delegated source closure')
        if any(self.pins.get(n)!=p for n,p in bmods.items()):
            raise ValueError('Delegated source differs before load')
        anchors = (
            (b1,'/workspace/p26-cell06-shapearrays-b1-controller-20261128/SOURCE_LOCK.json',
             3737,'4a3457b38743c7cc2b067a75a3670172208487e372f1cb4c0e40c20810b48109'),
            (r2,'/workspace/p26-cell06-family-revision4-r2-20261128/SOURCE_LOCK.json',
             2471,'ef736daf3aaaeadb8164ca9d5608fcad833cbcfc55c63a5d6a48375ad487f24d'))
        for supplied,path,size,sha in anchors:
            raw=_read(dict(path=path,bytes=size,sha256=sha))
            if json.loads(raw)!=supplied:
                raise ValueError('Expected externally anchored predecessor source lock')
        self.bound = {n:dict(p) for n,p in bmods.items()}

    def authorize(self,name):
        if name in LEGACY and (self.bound is None or self.pins.get(name)!=self.bound[name]):
            raise ValueError('Bind both verified predecessor locks before delegated load')
        if name not in self.pins:
            raise ImportError('Unlocked local import '+name)

    def source(self,name):
        self.authorize(name)
        return _read(self.pins[name])

    def compile(self,source,filename,mode,*args,**kwargs):
        names=[n for n,p in self.pins.items() if p['path']==filename]
        if len(names)!=1 or mode!='exec':
            raise ValueError('Unregistered nested compile source')
        raw=source.encode() if isinstance(source,str) else bytes(source)
        if raw!=self.source(names[0]):
            raise ValueError('Nested compile source bytes differ')
        code=builtins.compile(raw,filename,mode,*args,**kwargs)
        if not isinstance(code,types.CodeType):
            raise ValueError('Expected compiled source')
        self.codes[id(code)]=code
        return code

    def execute(self,code,globals=None,locals=None):
        if globals is None or self.codes.get(id(code)) is not code:
            raise ValueError('Unregistered exec')
        globals['__builtins__']=self.builtins()
        return builtins.exec(code,globals,locals)

    def importer(self,name,globals=None,locals=None,fromlist=(),level=0):
        if level:
            raise ImportError('Relative import unsupported')
        if name in self.pins:
            return self.load(name)
        if name.split('.')[0] not in sys.stdlib_module_names:
            raise ImportError('Unlocked module '+name)
        return builtins.__import__(name,globals,locals,fromlist,level)

    def builtins(self):
        return {**vars(builtins),'__import__':self.importer,'compile':self.compile,'exec':self.execute}

    def load(self,name):
        self.authorize(name)
        if name in self.loaded:
            return self.loaded[name]
        if name in self.loading:
            raise ValueError('Local import cycle')
        self.loading.add(name)
        try:
            item=self.pins[name]
            raw=self.source(name)
            module=types.ModuleType(name)
            module.__file__=item['path']
            module.__cached__=None
            module.__dict__['__builtins__']=self.builtins()
            code=builtins.compile(raw,item['path'],'exec',dont_inherit=True)
            self.codes[id(code)]=code
            builtins.exec(code,module.__dict__)
            self.loaded[name]=module
            self.executed.append(dict(item))
            return module
        finally:
            self.loading.remove(name)
