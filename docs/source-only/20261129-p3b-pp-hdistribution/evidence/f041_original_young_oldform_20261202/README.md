# F041 original Young oldform expansion

For a positive level \(N\), a character \(\chi\) modulo \(q>0\), and a positive dilation \(B\) with \(q^2B\mid N\), the original primitive character oldform satisfies
\[
E_{\chi,B}(s,z)=
\sum_{f\mid N}
  \left(\frac{N}{(f,N/f)}\right)^s
  A_{\chi,s}(f,qB)\,D_{\chi,f}(s,z)
\qquad(\Re s>1).
\]
Here \(A_{\chi,s}\) is the existing Young divisor kernel and \(D_{\chi,f}\) is the original B63 sum over the signed units of the denominator band \((f,N/f)\).

The original half-sum over signed primitive pairs is reindexed by reducing the two integral dilations. This is a bijection on the actual primitive pairs, including the axes. The exact physical base and both signed character evaluations survive the change of variables. The existing integral degeneracy conjugate establishes invariance of the resulting weight on each \(\Gamma_0(N)\) row orbit. Absolute convergence on the initial contour justifies grouping by the native cusp classes.

The denominator calculation identifies the exact coefficient from the row \((-c,a)\) of the inverse cusp frame. It preserves the original width factor and proves the character-kernel support condition \(q\mid(f,N/f)\). Grouping the signed units in each denominator gives the stated sum. B63 supplies the original \(D\), B64 the existing divisor kernel, and the earlier native geometry supplies the same normalized cusp series throughout.

The archive states this oldform through its literal primitive series evaluated at the physical dilation. The receipt marks the recovered definition explicitly, alongside archived declaration headers, loaded objects, and the pinned Lean/Mathlib verification.

F041 remains OPEN. This proves the original finite oldform-to-\(D\) formula on its initial half-plane. The identification with the continued nonprincipal ordinary family and the complete signed spectral estimate require further proofs.
