# F041 initial Young matrix and Cramer inversion

The original Young system at level \(q^2L\) uses the literal signed primitive-character oldform \(E_{\chi,b}(s,z)\) for each divisor \(b\mid L\). On \(\Re s>1\), the newly compiled statement is
\[
(E_{\chi,b}(s,z))_{b\mid L}
  = A_{\chi,s,L}
       \left(
       \left(\frac{q^2L}{(qj,q^2L/(qj))}\right)^s D_{\chi,qj}(s,z)
       \right)_{j\mid L}.
\]
The matrix \(A_{\chi,s,L}\) is the original B64 divisor kernel. The proof uses the finite oldform-to-\(D\) theorem and the actual character support to restrict the full level divisors to \(qj\) with \(j\mid L\). Its support bijection multiplies the base divisor by exactly \(q\), including levels with common prime factors.

Cramer's rule now recovers each original \(D_{\chi,qj}(s,z)\) from exactly this initial oldform vector. Its denominator is the determinant of the original matrix times the original level factor. The prior B64 theorem supplies the determinant nonvanishing, and the level factor is a complex exponential.

The receipt binds the original arithmetic declarations to the archive and records the two literal-initial specializations of its matrix and inverse statements. The archived critical-family statements use the ordinary continued function as the vector input. F041 remains OPEN. Identifying that function with the original nonprincipal character oldform on the initial half-plane and establishing its analytic continuation remain separate obligations.
