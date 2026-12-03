# F041: actual marked regular spectral level return

Baseline: `af0d1c43fd5a3cef0ed447bfadbee29f8f2a1091`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared F041; frozen 1106 analytic appendix,
ana:regular-norm, ana:regular-large-sieve, ana:spectral-polynomial.

Root: `ImbalancedChen.Part3.M001.f041ActualMarkedRegular_level_return_of_ABL_LS`.

Instantiate the already verified f041ActualMarkedRegular_fixed_level_of_ABL_LS
at every level in the original actual signed beta carrier. Each level
uses the same compatible regular spectral measure and Fourier rows for
its ABL and regular sieve inputs. The finite-scale loss is paid by
f041ActualRegularFiniteLoss_rectangular, using an actual nonzero
coefficient witness only where needed. The level count is at most 2Z,
and the squared coefficient masses sum exactly to the original packet
mass. Cauchy and norm_integral_le_integral_norm give the bound for
the complex spectral sum with the original C*sqrt(Z) scaling.
Reuse regular_level_scale from the verified regular continuous level
return. The endpoint is the ordinary24 polynomial, with the squared
marked packet cost (|a|*nu)^(7/32), explicit uniform classical input
constants and test constant, and x^epsilon physical height loss.

This proves the necessary regular spectral level aggregation relative
to the stated classical inputs. It does not assert their applicability
to an arbitrary measure or prove the complete geometric Kuznetsov
identity. The remaining cut includes identifying the compatible full
spectral family and its measure, supplying the cited estimates with
uniform constants, joining the regular and exceptional contributions
to the literal full-cusp geometric side, and paying the remaining
classical-input/test losses at the actual physical scales.
F041, F043 and hUpper remain open. No new external theorem proof,
axiom, or placeholder, no full CI or root DAG audit.

Verification: pinned Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
P2 task c8834f2c7a5847a6993968d70cad2922, exit 0,
104.9355318480084 s, peak RSS 6832295936 bytes.
Strict targeted build, named axiom audit, independent leanchecker:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4MarkedRegularLevelReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4MarkedRegularLevelReturn.lean
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4MarkedRegularLevelReturn
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA-256:
`bcf3c65c1a38a82495d0d152251c3e33d16eafcb1039fbfc74cd1408a6430be1`.
First attempt f934de1fb52c4a7bbf11250c0e16722c failed strict lint
on three implicit local bindings. Their names were corrected; the
mathematical statement and proof were not changed.
