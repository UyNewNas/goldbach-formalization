# F041 original K and I differential equations

The original real-order Maaß cusp-tail classifier needs the native first and second \(q\) derivatives of the fixed \(K_\nu(q)\) integral and the original Gamma-normalized \(I_\nu(q)\) series. Both functions solve the same modified Bessel equation on \(q>0\).

\[
q^2 f''(q)+q f'(q)-(q^2+\nu^2)f(q)=0.
\]

The \(K\) proof treats all complex orders and uses the original half-line integral
\[
K_\nu(q)=\int_0^\infty e^{-q\cosh u}\cosh(\nu u)\,du.
\]
The \(q\) derivatives come from dominated differentiation of successive integral moments. The ODE follows by integrating the original \(u\)-flux with zero endpoints. The \(I\) proof uses the original convergent series and applies for \(-1<\Re \nu\), including every nonnegative real order used by the real-tail classifier.

The \(K\) suppliers reuse the compiled tilted-cosh density, literal \(K\) integral, and complex-sinh bound from the B62 import environment. The \(I\) supplier reuses the compiled Gamma-series core calculus. The two positive-axis solution declarations from the archive retain their original namespaces and statements in Part3ActualKIBesselSolutions. The real-tail classifier can import them without bringing in the complex-strip small-\(q\) Wronskian calculation.

The verification receipt binds each declaration header to the original archival commit and records the original and B62 provider namespaces. The B62 environment uses root namespaces for the literal \(K\) integral and tilted-cosh density. Their definition bodies match the archive. The receipt also records source and object fingerprints and the independent replay of all five compiled modules. The declaration graph tracks both type and proof-value dependencies in the compiled environment.

F041 remains OPEN. These declarations provide the actual differential equations and the needed Abel identity for subsequent cusp-tail classification. The spectral estimates and the full signed spectral identity remain open.
