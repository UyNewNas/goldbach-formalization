import ImbalancedChen.F096FullLocalIntegral
import ImbalancedChen.Certificates.P2OriginalQ80PairedLogPayload

/-!
SOURCE_ONLY / NOT_ROOT_ACCEPTED.
F096 full-fibre half baseline. Reuse the historical proved logI interpreter;
this Q80 adapter is independent of the separate Q160 audit, not a claim of
identical integer endpoints. No asserted integral bound is a premise.
-/
namespace ImbalancedChen.F096FullFibreQ80

open ImbalancedChen.Certificates
open ImbalancedChen.Certificates.P2OriginalQ80PairedLogPayload
open P2HistoricQ80DefectLookup P2HistoricLogPointInterpreter

def fullQ80 (tl tr ul ur : ℚ) : I80 :=
  let lt := logI (tr/tl)
  let lu := logI (ur/ul)
  let ll := logI (ul/manuscriptA)
  let lr := logI (ur/manuscriptA)
  let first := (I80.point (1/manuscriptA)).mul lu
  let second := (I80.point (1/ur)).mul ((I80.point 2).add lr)
  let third := (I80.point (1/ul)).mul ((I80.point 2).add ll)
  ((I80.point (manuscriptK/8)).mul lt).mul ((first.add second).sub third)

theorem fullQ80_contains_closed_form (tl tr ul ur : ℚ)
    (htl : 0<tl) (htr : tl≤tr) (hal : manuscriptA≤ul) (hur : ul≤ur) :
    (fullQ80 tl tr ul ur).Contains
      (((manuscriptK : ℝ)/8)*Real.log (((tr/tl : ℚ):ℝ))*
       (Real.log (((ur/ul : ℚ):ℝ))/(manuscriptA : ℝ)+
        (Real.log (((ur/manuscriptA : ℚ):ℝ))+2)/(ur : ℝ)-
        (Real.log (((ul/manuscriptA : ℚ):ℝ))+2)/(ul : ℝ))) := by
  have hul := manuscriptA_pos.trans_le hal
  have ht := logI_contains_of_one_le (tr/tl)
    ((le_div_iff₀ htl).2 (by simpa using htr))
  have hu := logI_contains_of_one_le (ur/ul)
    ((le_div_iff₀ hul).2 (by simpa using hur))
  have hl := logI_contains_of_one_le (ul/manuscriptA)
    ((le_div_iff₀ manuscriptA_pos).2 (by simpa using hal))
  have hr := logI_contains_of_one_le (ur/manuscriptA)
    ((le_div_iff₀ manuscriptA_pos).2 (by simpa using hal.trans hur))
  have hfirst := I80.mul_contains (I80.point_contains (1/manuscriptA)) hu
  have hsecond := I80.mul_contains (I80.point_contains (1/ur))
    (I80.add_contains (I80.point_contains 2) hr)
  have hthird := I80.mul_contains (I80.point_contains (1/ul))
    (I80.add_contains (I80.point_contains 2) hl)
  have hbracket := I80.sub_contains (I80.add_contains hfirst hsecond) hthird
  have hprod := I80.mul_contains
    (I80.mul_contains (I80.point_contains (manuscriptK/8)) ht) hbracket
  unfold fullQ80
  convert hprod using 1
  push_cast
  ring

theorem fullQ80_contains_integral (tl tr ul ur : ℚ)
    (htl : 0<tl) (htr : tl≤tr) (hal : manuscriptA≤ul) (hur : ul≤ur) :
    (fullQ80 tl tr ul ur).Contains
      (ImbalancedChen.F096FullFibre.fullLocalIntegral
        (manuscriptK : ℝ) manuscriptA tl tr ul ur) := by
  have haR : (0 : ℝ)<manuscriptA := by exact_mod_cast manuscriptA_pos
  have htlR : (0 : ℝ)<tl := by exact_mod_cast htl
  have htrR : (0 : ℝ)<tr := by exact_mod_cast htl.trans_le htr
  have halR : (manuscriptA : ℝ)≤ul := by exact_mod_cast hal
  have hurR : (ul : ℝ)≤ur := by exact_mod_cast hur
  rw [ImbalancedChen.F096FullFibre.fullLocalIntegral_eq
    (manuscriptK : ℝ) haR htlR htrR halR hurR]
  simpa only [Rat.cast_div] using
    fullQ80_contains_closed_form tl tr ul ur htl htr hal hur

end ImbalancedChen.F096FullFibreQ80
