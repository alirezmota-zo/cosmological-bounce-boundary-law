# Private review record

The [original question](https://openrsi.foundation/openrsi-physics/commons/p/PC-006472/) asks for a physical selection principle and data, a law, or a matching rule for a specified class. The draft takes the deterministic option. It treats a noncompact inflationary region in a round closed, null-complete parent with a free minimally coupled massive scalar. A geometric averaged convergence hypothesis is imposed on the parent. The semiclassical equation, global Hadamard regularity and a specified branch of the gravitational equation are explicit inputs. The geometry, full entering state and its propagation are then determined. These conditions make a mathematical selection principle, without evidence that our own universe satisfies it.

This is a candidate complete answer within the stated class for author review. It does not verify the broader nonsymmetric extension, interacting fields, gravitons, a massless scalar, a graceful exit, or a measure on closed inflationary regions. The averaged-curvature postulate is stronger than a condition inferred from the de Sitter matter theorem alone. Other roots of the semiclassical consistency equation may exist on other branches.

## Source and proof checks

* The complete-null-line argument is intrinsic to round spatial slices and needs no asymptotic de Sitter assumption. The static-cap orientation is the southern future and northern past in the displayed embedding.
* The full differentiated covariance is obtained with a bulk mollifier. The pole is integrated over angles before taking the thin-strip limit. The Fourier diagonal is nonnegative on both half-lines by positivity on negative frequencies and reality. Only the smooth difference of the two-point functions is restricted directly.
* The original extension's massive scalar energy estimates and static-cap argument underlie Sections 4–5. The revised proof is self-contained and uses neither the original massless and graviton claims nor its weak-limit assertions.
* The invariant two-point function and frequency prescription use [Einhorn and Larsen, equations (12)–(16)](https://arxiv.org/pdf/hep-th/0209159#page=6). The scalar consistency equation uses [Gottschalk, Rothe and Siemssen, equation (17)](https://arxiv.org/pdf/2206.07774#page=14) with curvature coupling zero, the finite constants d₁ and d₂ absorbed, and K=π²/κ. The other references support the geometric motivation and the smooth Hadamard difference. All six source entries were checked against primary arXiv records or texts.
* No external review, universal claim, or publication status is asserted.

## Reproduction

The PDF was built locally with Tectonic 0.17.0 by running `tectonic --only-cached Selection.tex` with the required TeX files already cached. The eight pages rendered successfully. On a standard equipped TeX installation the source uses article, geometry, lmodern, amsmath, amssymb, amsthm and hyperref.

Run `python3 example.py` with assertions enabled. This standard-library calculation tests both endpoints of the manuscript's example and gives a tighter bracket using the digamma value at unity, the proved derivative estimate, harmonic-sum bounds on Euler's constant and Machin's formula. All assertions use rational arithmetic. The expected output is in example.log. This is a parameter example, independent of the general uniqueness proof.

For Lean use version 4.34.1 and a built mathlib tree at commit d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_BIN to the path of the lean executable and MATHLIB_DIR to the mathlib checkout with its dependencies built, using absolute paths. Run `sh build.sh`. The script reads compiled dependencies and checks Rigidity.lean without changing any repository. On the original machine the script also has working local defaults. The expected axiom report is in build.log.

| Lean declaration | What is checked |
|---|---|
| optical | Logarithmic derivative identity given the optical differential equation |
| cutoffBound | Local square bound from the integrated identity and Young inequality |
| noExpansion | Limit squeeze for a fixed local square integral, taking the nonnegative curvature deficit to zero |
| radius | Constancy of positive radius from zero logarithmic derivative |
| eliminateCross | Vanishing of a real cross term for a positive quadratic form with one zero diagonal |
| sameCurvature | Root uniqueness given a Lipschitz correction and the branch inequality |
| digammaNumerator | Denominator, numerator and derivative-numerator estimates for the series |
| stressBounds | Scalar implications of the displayed majorants for the energy density and derivative |
| rootInterval | Exact rational interval for H² given the secant identity and its slope bounds |

All nine checks use only the usual foundations reported by Lean. No formalization of the full spacetime, field theory, integration, distribution limits, spectral estimates, or existence argument is represented. Those are written proofs.
