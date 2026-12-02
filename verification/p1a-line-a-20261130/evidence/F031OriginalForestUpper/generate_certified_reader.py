"""Indexed reader for accepted Q80 blocks, avoiding a full linear array reduction."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent

PRELUDE = '''import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0624To0639

/-!
Exact F031 reader of the existing certified 256-node source blocks.
Median routing performs logarithmically many block comparisons; each final
lookup traverses at most one existing block. All 640 Rows suppliers are reused.
Unmatched indices retain the original sourceTable value. The constant prefix
uses its already proved source identity. No recurrence or node is recertified.
-/
namespace ImbalancedChen.P2OriginalCompactQ80CertifiedReader

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80NodeBlockCertificate
open P2OriginalCompactQ80CertifiedNodes

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

inductive ReaderTree where
  | leaf (start : ℕ) (values : List Node)
      (hrows : Rows start values) (hlen : values.length = 256)
      (hmax : start+256 ≤ 196609)
  | branch (pivot : ℕ) (left right : ReaderTree)

def ReaderTree.read : ReaderTree → ℕ → Node
  | .leaf start values _ _ _, i =>
      if start ≤ i ∧ i < start+256 then
        values[i-start]?.getD initialNode
      else sourceTable i
  | .branch pivot left right, i =>
      if i < pivot then left.read i else right.read i

theorem ReaderTree.read_eq (tree : ReaderTree) (i : ℕ) :
    tree.read i = sourceTable i := by
  induction tree with
  | leaf start values hrows hlen hmax =>
      by_cases hi : start ≤ i ∧ i < start+256
      · have hj : i-start < values.length := by omega
        have hs : start+(i-start) = i := by omega
        have hv := rows_sourceTable_at start values hrows (i-start) values[i-start]
          (by omega) (List.getElem?_eq_getElem hj)
        simpa only [ReaderTree.read, if_pos hi, List.getElem?_eq_getElem hj,
          Option.getD_some, hs] using hv.symm
      · simp only [ReaderTree.read, if_neg hi]
  | branch pivot left right ihLeft ihRight =>
      simp only [ReaderTree.read, ihLeft, ihRight, ite_self]

'''

def main():
    definitions=[]
    count=0
    def emit(lo,hi):
        nonlocal count
        if hi-lo==1:
            start=32769+256*lo
            return f'(ReaderTree.leaf {start} b{lo:04d} b{lo:04d}_sound (by rfl) (by decide))'
        mid=(lo+hi)//2
        a,b=emit(lo,mid),emit(mid,hi)
        result=f'(ReaderTree.branch {32769+256*mid}\n  {a}\n  {b})'
        if (hi-lo>=20 and (hi-lo<=40 or hi-lo==640)):
            name=f'readerPart{count:04d}';count+=1
            definitions.append(f'@[noinline] private def {name} : ReaderTree :=\n  {result}\n')
            return name
        return result
    tree=emit(0,640)
    src=PRELUDE+'\n'.join(definitions)+f'\ndef readerTree : ReaderTree := {tree}\n\n'
    src+='''def certifiedReader (i : ℕ) : Node :=
  if i ≤ 32768 then initialNode else readerTree.read i

theorem certifiedReader_eq : certifiedReader = sourceTable := by
  funext i
  by_cases hi : i ≤ 32768
  · have hs := (sourceTable_of_completed i (by omega)).trans (completedNode_initial i hi)
    simpa only [certifiedReader, if_pos hi] using hs.symm
  · simpa only [certifiedReader, if_neg hi] using ReaderTree.read_eq readerTree i

#print axioms ReaderTree.read_eq
#print axioms readerTree
#print axioms certifiedReader_eq

end ImbalancedChen.P2OriginalCompactQ80CertifiedReader
'''
    path=ROOT/'P2OriginalCompactQ80CertifiedReader.lean';path.write_text(src)
    assert all(src.count(f'b{i:04d}_sound')==1 for i in range(640))
    receipt={'source_commit':'de87ba29ee434c60d25ccca485e742a13ec88b53',
             'status':'SOURCE_CANDIDATE_NOT_COMPILED','blocks_reused':640,
             'nonconstant_nodes':163840,'constant_prefix_nodes':32769,
             'max_block_rows_read':256,'private_parts':count,
             'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
             'new_closed_formulas':0}
    (ROOT/'certified_reader_manifest.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))

if __name__=='__main__':
    main()
