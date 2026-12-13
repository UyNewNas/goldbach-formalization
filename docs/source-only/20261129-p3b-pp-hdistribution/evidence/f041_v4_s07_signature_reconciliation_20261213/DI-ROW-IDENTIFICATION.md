# F041.M / ext07: exact exceptional Fourier-row normalization route

Status: NATIVE_K_DEFINITION_MATCHED / SOURCE_DERIVATION_RELATIVE_TO_FROZEN_NORMALIZATION / ACTUAL_FAMILY_OPEN.

Baseline frozen manuscript b09e5791235ea2249ebc100db9d728251b276efa,
paper/release-20261106/en/analytic-appendix.tex, app:classical:
R^M = rho^DI = sqrt(|n|) rho^ABL. Keep this equality, not a
frequency-dependent replacement of the actual row.

## 1. Checked native K definition

On historical source pin e26103cd9bdf7b82f13f12c36c785e2d76ecde70,
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/
Part3ComplexOrderKPositiveFloor.lean defines complexOrderK by the literal
integral over (0,infinity) of exp(-q cosh u) cosh(nu*u).
For q>0 this is the ordinary modified Bessel K of DLMF 10.32.9
(https://dlmf.nist.gov/10.32.E9), not a rescaling. This identification
is at the mathematical definition level. No new external bound is added.

DLMF 13.18.9 (https://dlmf.nist.gov/13.18.E9) yields
W_{0,nu}(4*pi*|m|*y)=2*sqrt(|m|)*sqrt(y)*K_nu(2*pi*|m|*y).
Thus, in the standard ABL Whittaker expansion convention, the frozen
coefficient conversion gives exactly the existing native radial
factor 2*sqrt(y)*K_nu and the DI coefficient. There is no remaining
sqrt(|m|) to multiply into the row.

## 2. Actual row comparison, not an arbitrary array

For a fixed actual exceptional representative U, level z, the identical
cusp scaling, eigenvalue lambda and nonzero signed m, put
nu=sqrt(1/4-lambda), x=2*pi*|m|.
Let F_m(y) be its original unit-period Fourier integral (frameFourier).
The existing actual_normalized_cusp_frameFourier_eq_realK proves

    F_m(y) = 2*sqrt(y)*K_nu(x*y)*(realMaassKCoefficient(...)/2).

The existing actual_maass_basis_fourier_rows_of_quotient chooses R from
this very expansion on the same U and lambda. At y=1, the
actualRealK_ne_zero supplier (Part3RealBesselTailKSelection.lean)
makes the common factor nonzero. Therefore

    R(false,m) = F_m(1)/(2*K_nu(x)).

If the external DI row rho_DI is read from the same actual function,
same frame and same eigenvalue by the frozen normalization, then
F_m(1)=2*K_nu(x)*rho_DI(m), hence R(false,m)=rho_DI(m) exactly.
This reuses existing K-mode and value-at-height theorems
(Part3ActualRealMaassFourierGlobal.lean and Part3ActualRealMaassFourierK.lean).
No new arbitrary spectral row, no rescaled coefficient sequence,
no additional analytic theorem, no need for a new conditional wrapper.
Only positive m is needed for ext07.

## 3. Evidence boundary and outstanding work

Pascadi published section 3.3, (3.15), explicitly refers to DI p.264.
https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A
ABL published Section 6 explicitly changes from the Section 3 coefficient
normalization; the frozen manuscript fixes the exact sqrt(|m|) conversion.
https://www.sciencedirect.com/science/article/abs/pii/S0001870821005156

DI primary p.264 remains inaccessible (Goettingen article PDF only has
cover and contents). ABL original full Fourier expansion was not retrieved
in this round. Consequently the DI comparison above is a source-level
deduction RELATIVE TO the frozen conversion and standard Whittaker
expansion, not independently established primary-source equivalence.
DLMF references clarify definitions; they do not enlarge the registered
external analytic input list.

Next actual obligation: instantiate P13-P25 on the complete classical
Maass cusp eigenfamily (including the finite exceptional subtype),
verify representative/measure/cusp identification, and attach the
registered J bound to the height-one coefficient of that family.
Do not claim P58 or R22 formally discharged. No new Lean compilation
or independent kernel receipt in this round.

All 23 existing S07 candidate modules already have strict + independent
kernel passes, latest abdf67c327ea53f187b6dac88ddd22863c129296;
38 counted local declarations. Signature formal acceptance remains 0/81.
S07 and F041 remain open.
