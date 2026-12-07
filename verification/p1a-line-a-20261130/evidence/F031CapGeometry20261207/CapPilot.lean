import ImbalancedChen.P2OriginalCompactPrimitive2DCap
open ImbalancedChen.P2OriginalCompactPrimitive2DCap
theorem pilot0 : check (⟨(1/100),(1617/102400),(1/100),(1617/102400),(1/100),(1617/102400)⟩ : Rect) (⟨(153/256),(0),(0),(-3/8)⟩ : Plane) Witness.base = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot0
theorem pilot1 : check (⟨(2291/51200),(721/12800),(2291/51200),(721/12800),(193/3584),(721/12800)⟩ : Rect) (⟨(1/2),(1/2),(1/2),(1/2)⟩ : Plane) (Witness.tent .xyz) = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot1
theorem pilot2 : check (⟨(6361/102400),(3477/51200),(6361/102400),(3477/51200),(1523/25600),(6361/102400)⟩ : Rect) (⟨(17161617/26214400),(-175/512),(-175/512),(-175/512)⟩ : Plane) (Witness.tent .xyz) = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot2
theorem pilot3 : check (⟨(14501/204800),(7547/102400),(14501/204800),(7547/102400),(2081/30720),(14501/204800)⟩ : Rect) (⟨(1/2),(1/2),(1/2),(0)⟩ : Plane) (Witness.tent .xy) = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot3
theorem pilot4 : check (⟨(14501/204800),(7547/102400),(14501/204800),(7547/102400),(5919/81920),(7547/102400)⟩ : Rect) (⟨(1/2),(1/2),(0),(1/2)⟩ : Plane) (Witness.tent .xz) = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot4
theorem pilot5 : check (⟨(40269/409600),(20431/204800),(39083/409600),(9919/102400),(78979/819200),(9919/102400)⟩ : Rect) (⟨(1/2),(0),(1/2),(1/2)⟩ : Plane) (Witness.tent .yz) = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot5
theorem pilot6 : check (⟨(22803/204800),(18361/163840),(22803/204800),(18361/163840),(45661/409600),(18361/163840)⟩ : Rect) (⟨(1/2),(1/2),(0),(0)⟩ : Plane) (Witness.tent .x) = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot6
theorem pilot7 : check (⟨(25/128),(151/768),(78759/819200),(9919/102400),(1/100),(78759/819200)⟩ : Rect) (⟨(57/64),(-3/2),(0),(0)⟩ : Plane) Witness.above = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot7
theorem pilot8 : check (⟨(25/128),(151/768),(25/128),(151/768),(1/100),(9829/144000)⟩ : Rect) (⟨(305/512),(0),(0),(0)⟩ : Plane) Witness.above = true := by
  unfold check
  apply decide_eq_true
  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]
#print axioms pilot8
