import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf
open Set MeasureTheory
open ImbalancedChen.P2OriginalCompactPrimitive2DCap ImbalancedChen.P2OriginalCompactPrimitive2DLeaf ImbalancedChen.P2OriginalCompactPrimitive2DSoundness ImbalancedChen.OriginalThirdCompactPartitionSourceOnly
def leaf0 : Rect := ⟨(1/100),(1617/102400),(1/100),(1617/102400),(1/100),(1617/102400)⟩
def pieces0 : List ZPiece := [⟨(1617/102400),⟨(153/256),(0),(0),(-3/8)⟩,.base⟩]
def leaf1 : Rect := ⟨(1617/102400),(221/10240),(1/100),(1617/102400),(1/100),(1617/102400)⟩
def pieces1 : List ZPiece := [⟨(1617/102400),⟨(153/256),(0),(0),(-3/8)⟩,.base⟩]
def leaf2 : Rect := ⟨(1617/102400),(221/10240),(1617/102400),(221/10240),(1/100),(221/10240)⟩
def pieces2 : List ZPiece := [⟨(1617/102400),⟨(153/256),(0),(0),(-3/8)⟩,.base⟩,
⟨(221/10240),⟨(153/256),(0),(0),(-3/8)⟩,.base⟩]
def leaf3 : Rect := ⟨(221/10240),(849/25600),(1617/102400),(221/10240),(1/100),(221/10240)⟩
def pieces3 : List ZPiece := [⟨(1617/102400),⟨(153/256),(0),(0),(-3/8)⟩,.base⟩,
⟨(221/10240),⟨(153/256),(0),(0),(-3/8)⟩,.base⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem guard0 : leafGuard leaf0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem chain0 : chain leaf0 (1/100) (zmax leaf0) pieces0 := by decide +kernel
theorem actualLeaf0 : (∫ t in leafRegion leaf0, compactKernel t) ≤ q80 (boxCharge leaf0 pieces0) :=
  box_sound leaf0 pieces0 guard0 (fun _ => chain0)
#print axioms actualLeaf0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem guard1 : leafGuard leaf1 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem chain1 : chain leaf1 (1/100) (zmax leaf1) pieces1 := by decide +kernel
theorem actualLeaf1 : (∫ t in leafRegion leaf1, compactKernel t) ≤ q80 (boxCharge leaf1 pieces1) :=
  box_sound leaf1 pieces1 guard1 (fun _ => chain1)
#print axioms actualLeaf1
