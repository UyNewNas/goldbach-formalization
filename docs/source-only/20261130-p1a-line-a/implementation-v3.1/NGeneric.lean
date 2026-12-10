import LGSGeneric
open ImbalancedChen
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DCore P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DLogMoments P2OriginalCompactPrimitive2DFringeOuter
open P2OriginalCompactPrimitive2DOuter P2OriginalCompactPrimitive2DAffineCandidate
open P2OriginalCompactOriginalCertificateAcceptance
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31
abbrev IntegralProvider := ℚ → ℚ → ℚ → ℚ → Option (ℤ × ℤ)
def IntegralSound (I : IntegralProvider) : Prop :=
  ∀ A C l h v, I A C l h=some v → integral A C l h=v
def mapO {α β : Type} (f : α → β) (u : Option α) : Option β :=
  match u with | none => none | some x => some (f x)
def zipO {α β γ : Type} (f : α → β → γ) (u : Option α) (v : Option β) : Option γ :=
  match u,v with | some x,some y => some (f x y) | _,_ => none
def bind2O {α β γ : Type} (f : α → β → Option γ) (u : Option α) (v : Option β) : Option γ :=
  match u,v with | some x,some y => f x y | _,_ => none
theorem mapO_sound {α β : Type} (f : α → β) (u : Option α) (a : α) (out : β)
    (hu : ∀ x, u=some x → a=x) (h : mapO f u=some out) : f a=out := by
  cases u with
  | none => simp [mapO] at h
  | some x =>
    have ha := hu x rfl
    rw [ha]
    simpa [mapO] using h
theorem zipO_sound {α β γ : Type} (f : α → β → γ) (u : Option α) (v : Option β)
    (a : α) (b : β) (out : γ) (hu : ∀ x,u=some x → a=x)
    (hv : ∀ y,v=some y → b=y) (h : zipO f u v=some out) : f a b=out := by
  cases u with
  | none => simp [zipO] at h
  | some x =>
    cases v with
    | none => simp [zipO] at h
    | some y =>
      rw [hu x rfl,hv y rfl]
      simpa [zipO] using h
theorem bind2O_sound {α β γ : Type} (f : α → β → γ) (g : α → β → Option γ)
    (u : Option α) (v : Option β) (a : α) (b : β) (out : γ)
    (hu : ∀ x,u=some x → a=x) (hv : ∀ y,v=some y → b=y)
    (hg : ∀ x y z,g x y=some z → f x y=z) (h : bind2O g u v=some out) : f a b=out := by
  cases u with
  | none => simp [bind2O] at h
  | some x =>
    cases v with
    | none => simp [bind2O] at h
    | some y =>
      rw [hu x rfl,hv y rfl]
      exact hg x y out h
def oldPieceO (I : IntegralProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (exh eyh l h : ℚ) : Option ℤ :=
  if 2 ≤ A0 R p*((l+h)/2)+C0 p ∧ A0 R p < A1 R p then
    zipO (fun v w : ℤ × ℤ => ⌊(1-weight R p exh eyh)*(v.1:ℚ)+weight R p exh eyh*(w.1:ℚ)⌋)
      (I (A0 R p) (C0 p) l h) (I (A1 R p) (C0 p) l h)
  else mapO Prod.fst (I (A0 R p) (C0 p) l h)
theorem oldPieceO_sound (I : IntegralProvider) (hI : IntegralSound I)
    (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (exh eyh l h : ℚ) (v : ℤ)
    (hc : oldPieceO I R p exh eyh l h=some v) : oldPiece R p exh eyh l h=v := by
  by_cases hs : 2 ≤ A0 R p*((l+h)/2)+C0 p ∧ A0 R p < A1 R p
  · simp only [oldPieceO,if_pos hs] at hc
    simp only [oldPiece,if_pos hs]
    exact zipO_sound (fun v w : ℤ × ℤ => ⌊(1-weight R p exh eyh)*(v.1:ℚ)+weight R p exh eyh*(w.1:ℚ)⌋) _ _ _ _ _ (hI _ _ _ _) (hI _ _ _ _) hc
  · simp only [oldPieceO,if_neg hs] at hc
    simp only [oldPiece,if_neg hs]
    exact mapO_sound (Prod.fst : ℤ × ℤ → ℤ) _ _ _ (hI _ _ _ _) hc
def oldChargeO (I : IntegralProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (exh eyh : ℚ) : Option ℤ :=
  let l := left R
  let h := right R
  let a := A0 R p
  let c := C0 p
  if a=0 then oldPieceO I R p exh eyh l h else
    let k := (2-c)/a
    if l < k ∧ k < h then zipO (·+·) (oldPieceO I R p exh eyh l k) (oldPieceO I R p exh eyh k h)
    else oldPieceO I R p exh eyh l h
theorem oldChargeO_sound (I : IntegralProvider) (hI : IntegralSound I)
    (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (exh eyh : ℚ) (v : ℤ)
    (hc : oldChargeO I R p exh eyh=some v) : oldCharge R p exh eyh=v := by
  by_cases ha : A0 R p=0
  · simp only [oldChargeO,if_pos ha] at hc
    simp only [oldCharge,if_pos ha]
    exact oldPieceO_sound I hI _ _ _ _ _ _ _ hc
  · by_cases hs : left R < (2-C0 p)/A0 R p ∧ (2-C0 p)/A0 R p < right R
    · simp only [oldChargeO,if_neg ha,if_pos hs] at hc
      simp only [oldCharge,if_neg ha,if_pos hs]
      exact zipO_sound (fun a b : ℤ => a+b) _ _ _ _ _ (oldPieceO_sound I hI _ _ _ _ _ _) (oldPieceO_sound I hI _ _ _ _ _ _) hc
    · simp only [oldChargeO,if_neg ha,if_neg hs] at hc
      simp only [oldCharge,if_neg ha,if_neg hs]
      exact oldPieceO_sound I hI _ _ _ _ _ _ _ hc
def coreChargeO (I : IntegralProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (exl exh eyl eyh : ℚ) : Option ℤ :=
  zipO (fun v u => max 0 (v.2-u)) (I (newMean exl eyl) (-1) (left R) (right R)) (oldChargeO I R p exh eyh)
theorem coreChargeO_sound (I : IntegralProvider) (hI : IntegralSound I)
    (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (exl exh eyl eyh : ℚ) (v : ℤ)
    (hc : coreChargeO I R p exl exh eyl eyh=some v) : coreCharge R p exl exh eyl eyh=v := by
  unfold coreChargeO at hc
  unfold coreCharge
  exact zipO_sound (fun v : ℤ × ℤ => fun u : ℤ => max 0 (v.2-u)) _ _ _ _ _ (hI _ _ _ _) (oldChargeO_sound I hI _ _ _ _) hc
def actualCoreChargeO (I : IntegralProvider) (L : LogProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) : Option ℤ :=
  bind2O (fun x y : I80 => coreChargeO I R p
    ((R.x1-R.x0)*(Q:ℚ)/(x.hi:ℚ)) ((R.x1-R.x0)*(Q:ℚ)/(x.lo:ℚ))
    ((R.y1-R.y0)*(Q:ℚ)/(y.hi:ℚ)) ((R.y1-R.y0)*(Q:ℚ)/(y.lo:ℚ)))
    (L (R.x1/R.x0)) (L (R.y1/R.y0))
theorem actualCoreChargeO_sound (I : IntegralProvider) (hI : IntegralSound I)
    (L : LogProvider) (hL : LogSound L) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (v : ℤ)
    (hc : actualCoreChargeO I L R p=some v) : actualCoreCharge R p=v := by
  unfold actualCoreChargeO at hc
  unfold actualCoreCharge momentLo momentHi logWidth
  exact bind2O_sound (fun x y : I80 => coreCharge R p ((R.x1-R.x0)*(Q:ℚ)/(x.hi:ℚ)) ((R.x1-R.x0)*(Q:ℚ)/(x.lo:ℚ)) ((R.y1-R.y0)*(Q:ℚ)/(y.hi:ℚ)) ((R.y1-R.y0)*(Q:ℚ)/(y.lo:ℚ))) _ _ _ _ _ _ (hL _) (hL _)
    (fun x y z hz => coreChargeO_sound I hI _ _ _ _ _ _ z hz) hc
def rawChargeO (I : IntegralProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) : Option ℤ :=
  zipO (fun v u => max 0 (v.2-u.1)) (I (newMax R) (-1) (left R) (right R)) (I (A0 R p) (C0 p) (left R) (right R))
theorem rawChargeO_sound (I : IntegralProvider) (hI : IntegralSound I) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane)
    (v : ℤ) (hc : rawChargeO I R p=some v) : rawCharge R p=v := by
  unfold rawChargeO at hc
  unfold rawCharge
  exact zipO_sound (fun v u : ℤ × ℤ => max 0 (v.2-u.1)) _ _ _ _ _ (hI _ _ _ _) (hI _ _ _ _) hc
def pairedPieceO (I : IntegralProvider) (l h A C B D : ℚ) : Option ℤ :=
  let ac := P2OriginalCompactPrimitive2DPaired.chosen A C l h
  zipO (fun v u => max 0 (v.2-u.1)) (I (ac.1+B) (ac.2+D) l h) (I ac.1 ac.2 l h)
theorem pairedPieceO_sound (I : IntegralProvider) (hI : IntegralSound I) (l h A C B D : ℚ)
    (v : ℤ) (hc : pairedPieceO I l h A C B D=some v) : P2OriginalCompactPrimitive2DPaired.piece l h A C B D=v := by
  unfold pairedPieceO at hc
  unfold P2OriginalCompactPrimitive2DPaired.piece
  exact zipO_sound (fun v u : ℤ × ℤ => max 0 (v.2-u.1)) _ _ _ _ _ (hI _ _ _ _) (hI _ _ _ _) hc
def pairedUpperO (I : IntegralProvider) (l h A C B D : ℚ) : Option ℤ :=
  if A=0 then pairedPieceO I l h A C B D else
    let k := (2-C)/A
    if l < k ∧ k < h then zipO (·+·) (pairedPieceO I l k A C B D) (pairedPieceO I k h A C B D)
    else pairedPieceO I l h A C B D
theorem pairedUpperO_sound (I : IntegralProvider) (hI : IntegralSound I) (l h A C B D : ℚ)
    (v : ℤ) (hc : pairedUpperO I l h A C B D=some v) : P2OriginalCompactPrimitive2DPaired.pairedUpper l h A C B D=v := by
  by_cases ha : A=0
  · simp only [pairedUpperO,if_pos ha] at hc
    simp only [P2OriginalCompactPrimitive2DPaired.pairedUpper,if_pos ha]
    exact pairedPieceO_sound I hI _ _ _ _ _ _ _ hc
  · by_cases hs : l < (2-C)/A ∧ (2-C)/A < h
    · simp only [pairedUpperO,if_neg ha,if_pos hs] at hc
      simp only [P2OriginalCompactPrimitive2DPaired.pairedUpper,if_neg ha,if_pos hs]
      exact zipO_sound (fun a b : ℤ => a+b) _ _ _ _ _ (pairedPieceO_sound I hI _ _ _ _ _ _) (pairedPieceO_sound I hI _ _ _ _ _ _) hc
    · simp only [pairedUpperO,if_neg ha,if_neg hs] at hc
      simp only [P2OriginalCompactPrimitive2DPaired.pairedUpper,if_neg ha,if_neg hs]
      exact pairedPieceO_sound I hI _ _ _ _ _ _ _ hc
def fringeChargeO (I : IntegralProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) : Option ℤ :=
  zipO min (rawChargeO I R p) (pairedUpperO I (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p))
theorem fringeChargeO_sound (I : IntegralProvider) (hI : IntegralSound I) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane)
    (v : ℤ) (hc : fringeChargeO I R p=some v) : fringeCharge R p=v := by
  unfold fringeChargeO at hc
  unfold fringeCharge
  exact zipO_sound (min : ℤ → ℤ → ℤ) _ _ _ _ _ (rawChargeO_sound I hI _ _) (pairedUpperO_sound I hI _ _ _ _ _ _) hc
def pieceChargeO (I : IntegralProvider) (L : LogProvider) (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (isCore : Bool) : Option ℤ :=
  if isCore then actualCoreChargeO I L R p else fringeChargeO I R p
theorem pieceChargeO_sound (I : IntegralProvider) (hI : IntegralSound I) (L : LogProvider) (hL : LogSound L)
    (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (isCore : Bool) (v : ℤ) (hc : pieceChargeO I L R p isCore=some v) :
    pieceCharge R p isCore=v := by
  cases isCore
  · exact fringeChargeO_sound I hI _ _ _ hc
  · exact actualCoreChargeO_sound I hI L hL _ _ _ hc
def innerTotalO (I : IntegralProvider) (L : LogProvider) (R : Rect) (l : ℚ) : List ZPiece → Option ℤ
  | [] => some 0
  | p::ps => zipO (·+·) (pieceChargeO I L (withZ R l p.stop) p.plane (core R p.stop)) (innerTotalO I L R p.stop ps)
theorem innerTotalO_sound (I : IntegralProvider) (hI : IntegralSound I) (L : LogProvider) (hL : LogSound L)
    (R : Rect) (l : ℚ) (ps : List ZPiece) (v : ℤ) (hc : innerTotalO I L R l ps=some v) :
    innerTotal R l ps=v := by
  induction ps generalizing l v with
  | nil => simpa [innerTotalO,innerTotal] using hc
  | cons p ps ih =>
    simp only [innerTotalO] at hc
    simp only [innerTotal]
    exact zipO_sound (fun a b : ℤ => a+b) _ _ _ _ _ (pieceChargeO_sound I hI L hL _ _ _) (ih p.stop) hc
def roundedBoxChargeO (L : LogProvider) (R : Rect) (dg : Bool) (total : ℤ) : Option ℤ :=
  zipO (fun x y : I80 => Certificates.P2HistoricLogPointInterpreter.ceilDiv
    (total*x.hi*y.hi*(if dg then 2 else 4)) ((2:ℤ)^80*(2:ℤ)^80)) (L (R.x1/R.x0)) (L (R.y1/R.y0))
theorem roundedBoxChargeO_sound (L : LogProvider) (hL : LogSound L) (R : Rect) (dg : Bool) (total v : ℤ)
    (hc : roundedBoxChargeO L R dg total=some v) : roundedBoxCharge R dg total=v := by
  unfold roundedBoxChargeO at hc
  unfold roundedBoxCharge logWidth
  exact zipO_sound (fun x y : I80 => Certificates.P2HistoricLogPointInterpreter.ceilDiv (total*x.hi*y.hi*(if dg then 2 else 4)) ((2:ℤ)^80*(2:ℤ)^80)) _ _ _ _ _ (hL _) (hL _) hc
def boxChargeO (I : IntegralProvider) (L : LogProvider) (R : Rect) (ps : List ZPiece) : Option ℤ :=
  if zmax R ≤ 1/100 then some 0 else
    (innerTotalO I L R (1/100) ps).bind (roundedBoxChargeO L R (diag R))
theorem boxChargeO_sound (I : IntegralProvider) (hI : IntegralSound I) (L : LogProvider) (hL : LogSound L)
    (R : Rect) (ps : List ZPiece) (v : ℤ) (hc : boxChargeO I L R ps=some v) :
    boxCharge R ps=v := by
  by_cases hz : zmax R ≤ 1/100
  · simp only [boxChargeO,if_pos hz,Option.some.injEq] at hc
    simpa only [boxCharge,if_pos hz] using hc
  · simp only [boxChargeO,if_neg hz] at hc
    simp only [boxCharge,if_neg hz]
    cases hu : innerTotalO I L R (1/100) ps with
    | none => rw [hu] at hc; contradiction
    | some u =>
      rw [innerTotalO_sound I hI L hL _ _ _ _ hu]
      exact roundedBoxChargeO_sound L hL _ _ _ _ (by rw [hu] at hc; exact hc)
def numericCheck (I : IntegralProvider) (L : LogProvider) (row : Row) : Bool :=
  match boxChargeO I L row.rect row.pieces with
  | none => false
  | some v => decide (v ≤ row.upper)
theorem numericCheck_sound (I : IntegralProvider) (hI : IntegralSound I) (L : LogProvider) (hL : LogSound L)
    (row : Row) (hc : numericCheck I L row=true) : NumericOK row := by
  cases hv : boxChargeO I L row.rect row.pieces with
  | none => simp [numericCheck,hv] at hc
  | some v =>
    unfold NumericOK
    rw [boxChargeO_sound I hI L hL _ _ _ hv]
    simpa [numericCheck,hv] using hc
end F031V31
#print axioms F031V31.mapO_sound
#print axioms F031V31.zipO_sound
#print axioms F031V31.bind2O_sound
#print axioms F031V31.oldPieceO_sound
#print axioms F031V31.oldChargeO_sound
#print axioms F031V31.coreChargeO_sound
#print axioms F031V31.actualCoreChargeO_sound
#print axioms F031V31.rawChargeO_sound
#print axioms F031V31.pairedPieceO_sound
#print axioms F031V31.pairedUpperO_sound
#print axioms F031V31.fringeChargeO_sound
#print axioms F031V31.pieceChargeO_sound
#print axioms F031V31.innerTotalO_sound
#print axioms F031V31.roundedBoxChargeO_sound
#print axioms F031V31.boxChargeO_sound
#print axioms F031V31.numericCheck_sound
