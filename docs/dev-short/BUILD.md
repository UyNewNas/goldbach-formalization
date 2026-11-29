# Minimal build / certificate policy

Imported modules: **110** source-matched upstream modules (P6 conditional terminal closure **81**; P3 E1 adds **29**), plus **3 newly authored Lean files**: `ImbalancedChen.lean`, `Short1106Endpoints.lean` and `Short1106Scalars.lean` (**113 Lean files total**). This is **not** a 3,821-module migration.

Pinned compiler: Lean `v4.33.0-rc1`; Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`; goldbach-lean `09b97db5764ade1246bfb77206baa1b124760958`.

```bash
lake update
lake build ImbalancedChen
```

The root runs `#check` and `#print axioms` on the P6 conditional terminal. The list `[propext, Classical.choice, Quot.sound]` is compatible with a conditional theorem: it **does not mean that the analytic hypotheses were proved**.

Next: first reproduce this build, then prove missing supplier conditions **only** from 1106 manuscript formulas. Do not add SOURCE_ONLY candidate paths to this core until successful kernel compilation and source/TeX matching.

## Fresh 1106 endpoint F106
`ImbalancedChen.Short1106Endpoints` contains the freshly Lean-verified 3/4 scalar margin and its conditional eventual transfer. Build the whole updated root with `lake build ImbalancedChen` to verify its integration into this exact branch; never treat the conditional conclusion as the full 1106 theorem.
