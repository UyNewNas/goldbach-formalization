# F075 raw.rev1 — explicit small-last-coordinate tail

Status: analytic derivation checked; **not yet a Lean integral theorem or an
acceptance receipt**. This note closes the numerical shape of the tail that
must be formalized against the three existing lowerGainIdeal*Kernel functions.

## 1. Existing pointwise input

For each rank \(r=3,4,5\), the existing full-history kernel estimate is

\[
0\le K_r(t_1,\ldots,t_r)
\le C_0\,\mathbf 1_{t_1>\cdots>t_r>0}
       \prod_{j=1}^{r-1}\frac1{t_j},
\qquad C_0=\frac{36}{d_0^2},
\qquad d_0=\frac{1863}{56000}.
\]

The last coordinate has no reciprocal factor. This is exactly the
cancellation of the apparent inverse-square singularity; it is not a
bound on the un-subtracted parent or child profile separately.

## 2. Exact ordered-simplex tail

Let \(0<\epsilon\le h\), \(L=\log(h/\epsilon)\), and

\[
\Delta_r(h,\epsilon)=
\{0<t_r<\cdots<t_1<h:\ t_r<\epsilon\}.
\]

Define the positive majorant mass

\[
J_r(h,\epsilon)=
\int_{\Delta_r(h,\epsilon)}
\prod_{j=1}^{r-1}\frac{dt_j}{t_j}\,dt_r.
\]

Use logarithmic coordinates \(x_j=\log(h/t_j)\). The order reverses to
\(0<x_1<\cdots<x_r\), the last-coordinate restriction becomes
\(x_r>L\), and the measure becomes \(h e^{-x_r}\,dx_1\cdots dx_r\).
For fixed \(x_r\), the \((r-1)\)-simplex
\(0<x_1<\cdots<x_{r-1}<x_r\) has volume \(x_r^{r-1}/(r-1)!\).
Consequently

\[
J_r(h,\epsilon)
=\frac{h}{(r-1)!}\int_L^\infty e^{-x}x^{r-1}\,dx
=\epsilon\sum_{k=0}^{r-1}\frac{L^k}{k!},
\]

where the last equality is repeated integration by parts. Thus the tail
is not merely \(o(1)\): it has an explicit polynomial-logarithmic modulus.

In particular,

\[
\begin{aligned}
J_3&=\epsilon(1+L+L^2/2),\\
J_4&=\epsilon(1+L+L^2/2+L^3/6),\\
J_5&=\epsilon(1+L+L^2/2+L^3/6+L^4/24).
\end{aligned}
\]

## 3. Consequence for the six original gains

Since the three ideal kernels vanish off their ordered admissible regions,
the preceding pointwise majorant gives

\[
\int_{t_r<\epsilon}K_r(t)\,dt
\le \frac{36}{d_0^2}\,
\epsilon\sum_{k=0}^{r-1}
\frac{\log^k(h/\epsilon)}{k!}.
\]

Both original starts have \(h\le h_s=19/125\). With the common cutoff
\(\epsilon\le 1/100\), put
\(L_s=\log((19/125)/\epsilon)\). Monotonicity in \(h\) gives one
simultaneous bound for all six integrals. In particular, writing
\(P_j(L)=\sum_{k=0}^{j}L^k/k!\),

\[
\begin{aligned}
T_{a,3}&\le C_0\epsilon P_2(L_s),&
T_{a,4}&\le C_0\epsilon P_3(L_s),&
T_{a,5}&\le C_0\epsilon P_4(L_s),\\
T_{h,3}&\le C_0\epsilon P_2(L_s),&
T_{h,4}&\le C_0\epsilon P_3(L_s),&
T_{h,5}&\le C_0\epsilon P_4(L_s).
\end{aligned}
\]

After the original \(3+1\) multiplicities, the total discarded tail is at
most

\[
4C_0\epsilon\big(P_2(L_s)+P_3(L_s)+P_4(L_s)\big)
\le 12C_0\epsilon P_4(L_s).
\]

This is the exact quantitative form needed to choose the common positive
cutoff before the finite mesh, beta parameter, and target \(N\).

## 4. Formalization boundary

The scalar polynomial coefficients, positivity, and the original 3+1
weighted algebra now have Lean source in
ImbalancedChen/P5OriginalLowerGainFullLimit.lean
(f075LogTailPolynomial_three/four/five and
f075_six_log_tail_weighted_bound). They are source candidates, not yet
compiled or replay-accepted.

The remaining Lean bridge is measure-theoretic: identify the ordered
lowerGainPositiveBox integral restricted by t (Fin.last _) < epsilon with
J_r. The already accepted pointwise estimates f089_three_bound,
f089_four_bound, and f089_five_bound supply the integrand domination; the
current cutoff exhaustion theorem supplies convergence but not this explicit
rate.

Do not mark raw.rev1 complete until the three integral-tail inequalities
and their common 3+1 consumer compile and replay. This note does not
supply the small-prime beta error, fine-box rounding, the F043 signed-PP
bridge, or full F075 acceptance.
