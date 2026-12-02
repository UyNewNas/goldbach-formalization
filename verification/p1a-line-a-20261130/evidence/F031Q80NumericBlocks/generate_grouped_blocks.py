"""Group previously validated 256-row proof blocks without changing any proof.
Run beside generate_packed_blocks.py, in src with ImbalancedChen/ present.
Example: python3 generate_grouped_blocks.py 140 192 16 P2OriginalCompactQ80NodeBlocks0136To0139
The final group may be shorter; all boundaries are multiples of four.
Every original four-block endpoint declaration is retained.
Only imports and grouping of modules change. Candidate data remain untrusted."""
from pathlib import Path
import os, sys, tempfile
import generate_packed_blocks as g
def generate(start,end,group,previous):
    assert 0<=start<end<=640 and start%4==0 and end%4==0
    assert 4<=group<=32 and group%4==0
    root=Path.cwd()
    assert previous==g.BASE or (root/'ImbalancedChen'/(previous+'.lean')).is_file()
    with tempfile.TemporaryDirectory(prefix='grouped_q80_',dir=root) as tmp:
        try:
            os.chdir(tmp)
            Path('ImbalancedChen').mkdir()
            g.generate(start,end)
            for first in range(start,end,group):
                last=min(first+group,end)
                name=g.module(first,last)
                sections=[]
                for b in range(first,last,4):
                    s=Path('ImbalancedChen',g.module(b,b+4)+'.lean').read_text()
                    body=s[s.index(f'def b{b:04d} : List Node'):s.rindex('end '+g.NS)]
                    sections.append(body.rstrip())
                header=f'import ImbalancedChen.{previous}\n\n/-! Original Q80 integer rows, grouped for compilation. The original 256-row arithmetic checks, recurrence proofs and four-block endpoints are unchanged. -/\nnamespace {g.NS}\n\nopen P2OriginalCompactQ80EncloserSourceOnly\nopen {g.BASE}\n\n'
                path=root/'ImbalancedChen'/(name+'.lean')
                if path.exists():raise FileExistsError(path)
                path.write_text(header+'\n\n'.join(sections)+'\n\nend '+g.NS+'\n')
                print('GROUP',name,first,last,32769+256*first,32768+256*last,flush=True)
                previous=name
        finally:
            os.chdir(root)
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
