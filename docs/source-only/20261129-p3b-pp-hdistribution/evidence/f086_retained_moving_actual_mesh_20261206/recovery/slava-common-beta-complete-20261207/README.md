# S1 joint common beta continuation — 2026-12-07

B baseline 3b63344435011d248e6796d653778378170eecac, historical donor 16a367181195e5d27e4523c67d3cb7675c055286. Existing F043/F086 only, b=3/4. Previous nine verified isolated modules reused; no new mathematical statement, hypothesis, numerical coverage, production source modification or Phase II work.

## Acceptance

Lean 4.33.0-rc1. Each source verified against donor blob, compiled with lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>; owned-declaration audit via lean -j1 -DwarningAsError=true and independent leanchecker --verbose. All successful gates exit 0.

| Module | Compile s | Axiom audit s | Independent replay s | Owned declarations |
|---|---:|---:|---:|---:|
| P5ZU1011OriginalW16JointFactors | 5.31 | 3.98 | 4.69 | 5 |
| P5ZU1011OriginalW16JointSmallBeta | 5.89 | 4.23 | 4.69 | 2 |
| P5ZU1011OriginalSixteenNearCapCommonSmallParameters | 5.10 | 4.33 | 4.64 | 27 |
| P5OriginalCommonBetaActualParameters | 5.88 | 4.05 | 5.08 | 14 |
| P5OriginalJointCommonBetaModel | 5.80 | 3.88 | 4.74 | 6 |

54 owned declarations. Only propext, Classical.choice, Quot.sound. Tasks 93a0ca9531eb4c729aab19d58c8dcb73, e54caed8564c4b258cd56b98736d8559, c6be4cc3950b424ca418bba834b39c71, cb2f89f03b10465d9ec1c59994946485. First three task exit failures arose on subsequent modules, after the listed per-module successful gates. W16 alias expansion fixed using existing underlying completedBins; beta attachment and density transport repaired by direct unfold and cast/simp compatibility. CommonBetaActualParameters is unchanged donor source. Other four adapted source hashes do not match historical adapted bytes; no claim of production W627 acceptance.

## Actual roots

Task 216e50c715d246b3b8f25f96442f9fcc exit 0, including independent restore check.

- exists_original_joint_common_beta_model: 67698 visited refs, 10915 type refs, 67213 value refs, unresolved []. Actual proof-value edges to original_joint_source_upper, joint_density_eq_rows, exists_common_beta_ordinary_density_comparison, epsilonBudget_pos.
- selected_W_common_beta_monomials: 33517 visited refs, 6320 type refs, 33240 value refs, unresolved []. Actual proof-value edges to fixed_factors_uniform_residue and fixed_beta_attached_monomials.
- The latter W16 chain is NOT a proof-value dependency of the former model root; likewise exists_actual_common_beta_model is not a proof-value dependency of the joint model. Do not equate imports and actual dependencies.
- Both roots only approved foundation axioms. Counts overlap, not additive. Full P2 owner and historical FirstExit reindex not imported.

## Cache recovery and exact source identity

Incremental archive /workspace/line-b-w627-20261206/b-w627-common-beta-complete-20261207.zip.
838171 bytes, SHA256 d63818b578648f3b503aa4ff9c2258e742c5ca16caea5ad3381f610a5edd974f.
Requires matching previous archive b-w627-common-beta-partial-20261207.zip (16dc9e5952b3519a39362fe052f277d9e50ff5fa6ef8b9a5c6fb325f808f2cc2), earlier presieved joint archive, affine base and pinned Mathlib. 54 manifested member hashes passed. Extraction/overlay in restore-common-beta-complete-20261207; no use of the new objects from the original round during restored import.

ARCHIVE /workspace/line-b-w627-20261206/b-w627-common-beta-complete-20261207.zip 838171 d63818b578648f3b503aa4ff9c2258e742c5ca16caea5ad3381f610a5edd974f
RESTORE_HASH_PASS 54
MODULE ImbalancedChen.P5ZU1011OriginalW16JointFactors bfe5749d8c5c783933f58366cd52bd50537c7f25d7a83e192f96de05e6c1370b 575a5ca3873c3f68575e85eddde6c6dd293348ef2a6a38ff34467c3a6e6149aa f56b5cbae57acedc02abad9d39fe5d380c2e34647f74ddcf5abe24d7249e0bb5 historical_hash_match False
MODULE ImbalancedChen.P5ZU1011OriginalW16JointSmallBeta 10099c38af93395c98cb44a8ccdffd3848d4e683d39051fadde238f94ca23d98 e0e429788061ad28689c0d316a970d64f6416b0dc074d59e3fed073299d20e01 95081415d182ab926f6f861c2ed0b82a189438bbf45a8c88db03cf3bc2f8cdd6 historical_hash_match False
MODULE ImbalancedChen.P5ZU1011OriginalSixteenNearCapCommonSmallParameters 9b49a396a9f84217f7b80fdf7d706a4ebddf21634e8aed47a3776cc7edef33dd 81e45d50b57926281d0938e870a132390c942936021c26eca973981424543fa9 e48701183fc9db677b0354f5141ccbf5fedc76e6e5d6fce60cedd01101bab638 historical_hash_match False
MODULE ImbalancedChen.P5OriginalCommonBetaActualParameters 68e3458c146c0457e4f9c028199c609ca75d4d8954a2c575ab8315047c29e28d 394c48f6d8a4080d7786c30667c0b36d9be31d0260501988b1ce6d4f45053ca7 871eb6e63da4bafdc357f20c8ea75d6d9c49cdd57d42e7f040fb3c2a9e0d8116 historical_hash_match True
MODULE ImbalancedChen.P5OriginalJointCommonBetaModel 1f840411c7c33cb293ea752a6c39afe8ba8c8c01ab231c59c808f8d35f9f2d8d 17384eb4f332db6d8d6a7c68b0fb72f97b6cbb70e6a3e8f4228ef30ede3efa34 95d538b176bac364f51e1e26f2418228b32502d7a0dd41fda679e2cc8e52ed87 historical_hash_match False
RESTORE_IMPORT_AND_DAG_PASS
dd95b89223828c296a3cb95b900a72c1779bee4a1d926dc0c6da55042bb922f4  /workspace/line-b-w627-20261206/common-beta-joint-20261207/log/AuditJointCommonBetaRoots.log
dd95b89223828c296a3cb95b900a72c1779bee4a1d926dc0c6da55042bb922f4  /workspace/line-b-w627-20261206/restore-common-beta-complete-20261207/restore-check.log
7f130c87abca41361ba6c4ed4d5a21b4d4222e12c9249860b6f505c67d65baab  /workspace/line-b-w627-20261206/restore-common-beta-complete-20261207/checkpoint-manifest.json


Actual binary archive retained on Slava worker. GitHub Release upload not available through current connector; this record is not a remote binary backup. Preserve archive and previous checkpoints.

## Exact patches relative to donor

```diff
--- a/ImbalancedChen/P5OriginalJointCommonBetaModel.lean
+++ b/ImbalancedChen/P5OriginalJointCommonBetaModel.lean
@@ -79,7 +79,7 @@
   have hs := (Finset.mem_filter.mp ht).1
   have hlegal := U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht
   have hz : U1011OriginalSixteenJointNearCapCompiler.Z n N eta t≤(slots t 3:ℝ) := by
-    simpa only [slots,Matrix.cons_val_three] using hlegal.2.2.1
+    simpa [slots] using hlegal.2.2.1
   have hb := fullPrefix_coprime_lowered_sieve hs hz
   have hdvd := (Nat.mem_divisors.mp (rowSupport_subset_full_divisors hw hr)).1
   rw [currentChen_actualSmallPrimeProduct_eq_sieveProduct N _ _ (Nat.le_ceil _)] at hdvd
@@ -98,7 +98,7 @@
         ∑t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
           ∑r∈rowSupport n N eta w t,
             rowCoefficient n N eta w B t r/(Nat.totient (fullPrefix t*r):ℝ) := by
-      simpa only [jointDensity,physicalDensitySum,one_div,div_eq_mul_inv] using hp.symm
+      simpa only [jointDensity,physicalDensitySum,one_div,div_eq_mul_inv,one_mul] using hp.symm
     _ = _ := by
       apply Finset.sum_congr rfl
       intro t ht
--- a/ImbalancedChen/P5ZU1011OriginalSixteenNearCapCommonSmallParameters.lean
+++ b/ImbalancedChen/P5ZU1011OriginalSixteenNearCapCommonSmallParameters.lean
@@ -97,7 +97,11 @@
     exact_mod_cast kappaMax_le_cell eta _ hj
   have hβ : (ellMax n eta:ℝ)≤(cellDelta n eta (owner n (coordinates N t)):ℝ)/2 := by
     exact_mod_cast ellMax_le_cell eta _ hj
-  have heighth : (kappaMax n eta:ℝ)≤(1/8:ℝ) := by exact_mod_cast kappaMax_le_eighth n eta
+  have heighth : (kappaMax n eta:ℝ)≤(1/8:ℝ) := by
+    have h : ((kappaMax n eta : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) :=
+      Rat.cast_le.mpr (kappaMax_le_eighth n eta)
+    norm_num at h
+    exact h
   exact ⟨hk.trans heighth,hk.trans hκ,hβ⟩
 
 theorem selected_W_delta {n : ℕ} (eta : ℚ) (j : Grid n) (hW : boxPolicy (gridBox n j)=wPolicy) :
--- a/ImbalancedChen/P5ZU1011OriginalW16JointFactors.lean
+++ b/ImbalancedChen/P5ZU1011OriginalW16JointFactors.lean
@@ -68,8 +68,8 @@
       · simpa [firstThree] using slots_pos hj 2)
   have hlate := (native_W_critical hN hj B eta heta hvalid hpositive htest hbox).2.2.2
   have hZ := (U1011OriginalW16JointNative.near_cap_legality hN ht B eta heta hvalid hpositive htest hbox).2.2.1
-  have h32 : (slots t 3:ℝ)≤slots t 2 := by
-    exact_mod_cast ((slots_strictAnti hj) (by norm_num : (2:Fin 4)<3)).le
+  have h32 : (slots t 3:ℝ) ≤ slots t 2 := by
+    exact_mod_cast ((slots_strictAnti hj) (by decide : (2:Fin 4)<3)).le
   have hslots : ∀q∈input,(0:ℝ)<q ∧ (q:ℝ)≤U := by
     intro q hq
     rcases List.mem_cons.mp hq with rfl|hq
@@ -92,12 +92,14 @@
       (completedBins B eta N t A tail).right.prod=fullPrefix t*tail.prod := by
     have hh : (((completedBins B eta N t A tail).left.prod*(completedBins B eta N t A tail).middle.prod*
         (completedBins B eta N t A tail).right.prod:ℕ):ℝ)=((fullPrefix t*tail.prod:ℕ):ℝ) := by
-      simpa [completedBins,total,wp,actualNatList_cast_prod,input,initial,fullPrefix,
-        Fin.prod_univ_succ,List.prod_append,Nat.cast_mul,mul_assoc] using hprod
+      have hlist : [slots t 0,slots t 1] ++ input = specified t ++ tail := rfl
+      rw [hlist] at hprod
+      simpa only [completedBins,U1011OriginalW16NearCapFactors.completedBins,total,wp,actualNatList_cast_prod,input,initial,
+        List.prod_append,U1011OriginalW16AttachedWellSupport.specified_product,Nat.cast_mul] using hprod
     exact_mod_cast hh
   have hnatpos : 0<(completedBins B eta N t A tail).left.prod ∧
       0<(completedBins B eta N t A tail).middle.prod ∧ 0<(completedBins B eta N t A tail).right.prod := by
-    simpa only [Positive,wp,actualNatList_cast_prod,Nat.cast_pos] using hpos
+    simpa only [Positive,wp,actualNatList_cast_prod,Nat.cast_pos,completedBins,U1011OriginalW16NearCapFactors.completedBins,input,initial] using hpos
   refine ⟨htrace,hnat,hnatpos,?_⟩
   rcases hcases with hbounded|⟨hlo,hhi,hleft,hright⟩
   · exact Or.inl hbounded
--- a/ImbalancedChen/P5ZU1011OriginalW16JointSmallBeta.lean
+++ b/ImbalancedChen/P5ZU1011OriginalW16JointSmallBeta.lean
@@ -66,7 +66,9 @@
       _ = _ := by rw [←Real.rpow_mul_natCast hn0.le]; congr 1; norm_num; ring
   have heLog := (Real.le_rpow_iff_log_le hePos hn0).1 hePower.le
   have hdQ := (rational_parameters B eta heta hvalid hpositive htest).2.2.1
-  have hd : 0≤delta := by exact_mod_cast hdQ.le
+  have hd : 0≤delta := by
+    change (0:ℝ) ≤ (U1011OriginalW16NearCapNative.delta B eta:ℝ)
+    exact_mod_cast hdQ.le
   have hellL := mul_le_mul_of_nonneg_right hellsmall hL.le
   have hdL := mul_nonneg hd hL.le
   change abc.1*abc.2.1*(e*abc.2.2)=e*(fullPrefix t*tail.prod) ∧
@@ -77,7 +79,7 @@
       _ = _ := by rw [hprod]
   · intro kappa hk0 hk
     obtain ⟨hfirst,hsecond,hthird⟩ := huniform kappa hk0 hk
-    simp only [Nat.cast_mul]
+    simp only [attachedFactors,U1011OriginalW16NearCapSmallBeta.attachedFactors,Nat.cast_mul]
     refine ⟨?_,?_,?_⟩
     · calc
         A^2*(abc.2.1:ℝ)*((e:ℝ)*(abc.2.2:ℝ))^2 =
@@ -93,20 +95,24 @@
           mul_le_mul he2 hsecond (by positivity) (Real.rpow_nonneg hn0.le _)
         _ = (N:ℝ)^(2-4*delta+2*ell) := by rw [←Real.rpow_add hn0]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
-    · have hthirdLog := (Real.le_rpow_iff_log_le (by positivity : (0:ℝ)<
+    · change (A*((e:ℝ)*(abc.2.2:ℝ))/(abc.2.1:ℝ))^(7/16:ℝ)*A*
+        (abc.1:ℝ)*(abc.2.1:ℝ)^5*((e:ℝ)*(abc.2.2:ℝ))^2 ≤
+          (N:ℝ)^(2-2*delta)
+      have hthirdLog := (Real.le_rpow_iff_log_le (by positivity : (0:ℝ)<
           (A*(abc.2.2:ℝ)/(abc.2.1:ℝ))^(7/16:ℝ)*A*(abc.1:ℝ)*(abc.2.1:ℝ)^5*(abc.2.2:ℝ)^2) hn0).1 hthird
       rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
         Real.log_mul (by positivity) ha.ne',Real.log_mul (by positivity) hApos.ne',
         Real.log_rpow (div_pos (mul_pos hApos hc) hb),
         Real.log_div (mul_ne_zero hApos.ne' hc.ne') hb.ne',Real.log_mul hApos.ne' hc.ne'] at hthirdLog
-      simp only [Real.log_pow] at hthirdLog
+      simp only [Real.log_pow,Nat.cast_ofNat] at hthirdLog
       apply Real.le_rpow_of_log_le hn0
       rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
         Real.log_mul (by positivity) ha.ne',Real.log_mul (by positivity) hApos.ne',
         Real.log_rpow (div_pos (mul_pos hApos (mul_pos hePos hc)) hb),
         Real.log_div (mul_ne_zero hApos.ne' (mul_ne_zero hePos.ne' hc.ne')) hb.ne',
         Real.log_mul hApos.ne' (mul_ne_zero hePos.ne' hc.ne')]
-      simp only [Real.log_pow,Real.log_mul hePos.ne' hc.ne']
+      simp only [Real.log_pow,Nat.cast_ofNat,Real.log_mul hePos.ne' hc.ne']
+      dsimp only [delta] at hdL ⊢
       nlinarith only [hthirdLog,heLog,hellL,hdL]
 
 end

```

## Terminal delta

S1/F043/F086 -> actual common-beta physical coefficient and W16 uniform monomial inputs -> existing WholeCellGeometry/WholeCellPP and W endpoint grouping. Prior W16 factor compatibility blocker and five isolated supplier modules accepted. Subsequent real whole-cell coefficient/distribution construction, retained W grouping and signed PP still open; do not assert analytic closure. Full P2 owner migration and final analytic applicability remain separate. No new F formula or S1 root closed; zero new numerical coverage. No production source changes and no modifications to A/C/G19/S2. Reuse-first calibration reference attachment unavailable; actual frozen short lock and existing source governed.
