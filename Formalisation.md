# PC-6472 · Formalisation and verification

**A boundary law for inflation at a regular cosmological bounce**  
Ali Reza Motavalli · 30 December 2026

[Integrated manuscript](Paper.pdf) · [LaTeX](Paper.tex) · [Lean imports and equivalence](Lean/Unified.lean) · [Transcript audit](Checks/audit.log) · [SHA-256 manifest](SHA256SUMS)

## The mathematical claim

The unconditioned sample is a regular marked minimum of the scale factor in a closed homogeneous Einstein–scalar model. Distinct minima count separately. Equation (8) asks for stationarity of the relative density in comparisons made by varying the potential between unchanged endpoints. This physical postulate is an input. The theorem proves existence and uniqueness of a law satisfying it within the absolutely continuous class. The Borde–Guth–Vilenkin length argument supplies no such selection rule.

Theorem 1 covers a positive, non-constant smooth periodic potential in one field and any positive smooth potential on a compact connected Riemannian target without boundary of dimension at least two. The general result selects a probability on the entire marked section and supplies unique local evolution through each mark. Theorems 4 and 7 concern the further global questions for the specified one-field cosine model.

## Entry points

Names below are relative to the Lean namespace `PC6472`. Import `Unified` to load both developments with their shared dependencies.

| Manuscript | Formal result | Interpretation |
|---|---|---|
| Theorem 1, arclength | [`Physics.periodic_selection`](Lean/Periodic.lean) | Admissibility is equivalent to equality to the normalised law. Every allowed mark has a unique local constrained solution with the two strict signs of the Hubble rate. |
| Theorem 1, dimension at least two | [`Multi.marked_probability`](Lean/ManyAC.lean) | The outer unique existential selects the field volume. The inner equivalence selects the probability. [`BoundaryLaw`](Lean/ManyResult.lean) includes exact mass, the joint law, independence, local existence and uniqueness, and agreement of the germs on overlaps. |
| Equation (8) | [`Unified.blind_iff`](Lean/Unified.lean) | With weight one and the same arclength trials, the signed plane determinant test is equivalent to the absolute determinant test. |
| Theorem 4 and §7 | [`main`](Lean/Main.lean) | Exact cosine law and canonical area, positive lower bound, complete histories with two exits, both limiting energies, the field equations and the moving causal geodesic crossing on the constructed open set. |
| Theorem 7 | [`selected_exits`](Lean/PC6472.lean) | The larger event is Borel with positive probability, a canonical conditional law, unique complete histories, strict deceleration intervals and the spacetime equations. |
| §9 | [`Tails.counterexample`](Lean/Tails.lean) | The two exact conditional probabilities on a square disprove a density-independent rate for arbitrary continuous weights. This is a calculation about conditioning. |

## One postulate and two coordinate descriptions

The common test is `∂ε ∫_C f(z) (ψj)(Sε(z)) |det D_z Sε(z)| dz = 0` at zero. The postulate quantifies over actual passages. It requires no probability for the changed theory, differentiability of the density, spanning hypothesis or assumed adjoint representation. The factor W to the field dimension cancels.

In [Unified](Lean/Unified.lean), `jac_eq` computes the determinant in the coordinate basis. The theorem `window_positive` proves uniform positivity for small parameters on each compact test window, using the identity at zero. Thus `window_eq` identifies the integrals on a neighbourhood of zero. Theorems `stable_iff` and `blind_iff` transfer the derivative and then the quantifiers over the actual comparisons. This identifies the weak tests on the same space. It does not assert an equivalence between the geometric representations of different target dimensions.

### One field

In [Experiment](Lean/Experiment.lean), `Physics.Trial` evolves an actual change V + εδ from a regular mark. Its endpoint is read on a fixed branch of the original dynamics. The endpoints are outside the support of δ. The time parameter on the trial is rescaled to [0,1]. A `Reading` must be attained by an actual reference trajectory, agree with momentum coordinates at zero Hubble rate, and have zero derivative in the reference flow direction. The field stays in the interior of a fundamental interval during the experiment. [Periodic](Lean/Periodic.lean) extends the test smoothly across the cut and proves that the changed and reference trajectories lift to constrained solutions with the very same joining state.

The only invariance postulate is `Physics.Blind`. It quantifies over these smooth local trials. For a smooth compactly supported test ψ and any compact window K inside the chart containing its support, the derivative at zero of the integral of

    f(z) ψ(Sε(z)) det D_z Sε(z)

over K must vanish. The constant factor W in the area drops out. The determinant belongs to the pullback of test area. At first order this weak formulation differentiates the smooth test and its Jacobian. It makes sense for an integrable density, and the window excludes remote preimages introduced by extending a chart. The signature of [`Physics.Admissible`](Lean/PhysicalLaw.lean) requires a probability with a non-negative locally integrable density on the plane relative to canonical area restricted to the half-open period and open momentum strip. A density on the finite strip may be extended by zero. The cut and the frozen set have zero area.

The proof first chooses a reference time and chart. The potential test can then be chosen with arbitrarily small support inside the moving arc. Only the allowed parameter neighbourhood depends on this choice. The analytic steps use the following files.

| Step | Modules and checked content |
|---|---|
| Path solver | [PathSpace](Lean/PathSpace.lean), [Superposition](Lean/Superposition.lean), [ImplicitPath](Lean/ImplicitPath.lean), [SmoothFlow](Lean/SmoothFlow.lean) prove smooth composition on continuous paths, integration, an implicit solution operator and a smooth local flow. |
| Physical variation | [Variation](Lean/Variation.lean), [Duhamel](Lean/Duhamel.lean), [Endpoint](Lean/Endpoint.lean) give the fixed-time perturbed path and the derivative of the endpoint reading, using equation (9). |
| Coordinates and lift | [MarkChart](Lean/MarkChart.lean), [Lift](Lean/Lift.lean), [Propagation](Lean/Propagation.lean), [FullPassage](Lean/FullPassage.lean) construct the transverse projection, propagate the positive Friedmann domain and match the constrained lifts. |
| Differentiating the postulate | [WeakMap](Lean/WeakMap.lean) proves the Jacobian derivative, weak integral differentiation and the converse. The resulting distributional equation is ∫ f div(ψX) = 0. Constant densities satisfy the postulate. |
| Actual tests and adjoints | [FirstIntegral](Lean/FirstIntegral.lean), [Realise](Lean/Realise.lean), [Assemble](Lean/Assemble.lean) use the differential of a reference first integral, the smooth inverse on the moving arc and an extension of the time test by zero. Every test uses the same reference orbit and physical κ. |
| Span | [Selection](Lean/Selection.lean), [Adjoint](Lean/Adjoint.lean), [Passage](Lean/Passage.lean) prove the adjoint sign argument, annihilator vanishing and existence of two independent local responses. Division by the velocity is confined to the punctured arc. |
| Constancy | [Frame](Lean/Frame.lean), [Rigidity](Lean/Rigidity.lean), [Strip](Lean/Strip.lean) invert the local frame on test functions, prove almost-everywhere constancy and establish connectedness off the cut and frozen set. |
| Discharge of the representation | [Experiment](Lean/Experiment.lean) and [PhysicalLaw](Lean/PhysicalLaw.lean) prove `Physics.available`, `admissible`, `selected` and `unique_law`. The cosine instance and general periodic result use these proofs. |

The comments in [Passage](Lean/Passage.lean) and [Answer](Lean/Answer.lean) describe the hypotheses of those intermediate results. In particular `Passage.Available` is an intermediate proposition. Its proof in `Physics.available` instantiates the representation with the actual dynamics. The final statements do not take it as an additional input.

The absolute continuity formulation in the paper uses the usual density representation for a finite measure. On the half-open strip the factor W is constant. Extending a nonnegative density of a probability by zero outside the strip gives a globally integrable plane function. In the opposite direction, a weighted restriction is absolutely continuous. This identification explains the use of the existential density formulation in the arclength statement.

### Several fields

The proof constructs a presentation of the metric and a measurable reference frame, so the universal quantifiers over these objects have witnesses. It proves the result for each compatible presentation of the supplied atlas, including different local frame choices and restrictions.

The field space is a compact, connected, Hausdorff, second-countable space with the Borel measurable structure. The data give one open coordinate chart about each point, with smooth transitions on their overlaps. The coordinate metric is smooth, symmetric, positive definite and transforms by pullback. The potential is smooth in each chart and strictly positive. The gravitational coupling is positive. No non-constancy condition on the potential is needed here.

The metric is specified in [ManyMetric](Lean/ManyMetric.lean). Frame components are used for momenta. The weight j is the absolute determinant of the inverse orthonormal frame. The changed and reference arcs in the comparison stay within the chosen field chart. In the arclength case the changed arc stays within the cut interval and the reference arc may use the real lift. The several-field theorem proves the density representation and independence from the representative in [ManyAC](Lean/ManyAC.lean).

| Part of the argument | Where to inspect |
|---|---|
| Local Gram–Schmidt construction, Koszul coefficients and smooth extensions on smaller chart domains | [ManyOrthonormal](Lean/ManyOrthonormal.lean), [ManyKoszul](Lean/ManyKoszul.lean), [ManyPresentation](Lean/ManyPresentation.lean), [ManyMetric](Lean/ManyMetric.lean) |
| Metric compatibility, torsion, the coordinate equation, changes of frame and the matching of germs | [ManyConnection](Lean/ManyConnection.lean), [ManyOverlap](Lean/ManyOverlap.lean), [ManyChange](Lean/ManyChange.lean), [ManyReference](Lean/ManyReference.lean) |
| Momentum inversion, unique scale, constraint propagation, two-sided matching and reversal | [Momentum](Lean/Momentum.lean), [ManyLift](Lean/ManyLift.lean), [ManyMatching](Lean/ManyMatching.lean) |
| Cotangent Jacobian, Riemannian measure, uniqueness and independence from restrictions of the given charts | [ManyLiouville](Lean/ManyLiouville.lean), [ManyVolume](Lean/ManyVolume.lean), [ManyUnique](Lean/ManyUnique.lean), [ManyIntrinsic](Lean/ManyIntrinsic.lean) |
| Local solution operator, original reading, actual changed trajectory, first variation and global extension of compactly supported potential changes | [SmoothFlow](Lean/SmoothFlow.lean), [ManyChart](Lean/ManyChart.lean), [ManyEndpoint](Lean/ManyEndpoint.lean), [ManyTrial](Lean/ManyTrial.lean), [ManyPotential](Lean/ManyPotential.lean) |
| Jacobian differentiation and weak invariance, construction of time tests, elimination of an annihilator, local rigidity | [ManyComparison](Lean/ManyComparison.lean), [ManyTests](Lean/ManyTests.lean), [ManyDual](Lean/ManyDual.lean), [ManyAnnihilation](Lean/ManyAnnihilation.lean), [ManyLocal](Lean/ManyLocal.lean), [ManyFrame](Lean/ManyFrame.lean), [Rigidity](Lean/Rigidity.lean) |
| Null sets, density transport, gluing, exact mass, joint law, representative independence and the final equivalence | [ManyAtlas](Lean/ManyAtlas.lean), [ManyTransport](Lean/ManyTransport.lean), [ManyDensity](Lean/ManyDensity.lean), [BallLaw](Lean/BallLaw.lean), [ManyLaw](Lean/ManyLaw.lean), [ManyAC](Lean/ManyAC.lean) |

The short-passage proof constructs the smooth reading by inverting a transverse flow. It realises both tangential and normal tests by smooth functions of the field. In particular, a field initially at rest with nonzero differential of the potential has a nonzero coordinate acceleration. The construction uses only interior times to divide by a component of the velocity. The zero section is null for the final probability argument.

## Spacetime, probability and the one-field global construction

The Lean parameters `m` and `A` in the cosine files stand for the floor V_min and amplitude V₁. In the manifold files `m` means dimension. The assumptions on the cosine are those in equation (14), with κ, V_min, V₁ and F positive. In the paper N is any prescribed finite nonnegative number. The formulae (17) and (18) give the patch E_T and its positive lower bound.

The event in `selected_exits` imposes strict expansion away from the mark, initial acceleration with gain exceeding exp(N) and a later strict loss of acceleration on each side. It contains the explicit patch. The proof of both limiting energies and of an eventually negative average into the extended past in `main` applies to the patch. The conditional probability formula for the larger event does not require those limits. Selection is applied **before** conditioning. No invariance assumption on the conditioned law is made.

| Part of the paper | Modules and checked content |
|---|---|
| §§1–2, marked data | [Momentum](Lean/Momentum.lean), [CanonicalForm](Lean/CanonicalForm.lean), [Law](Lean/Law.lean) derive the radial bijection, the lapse equation, canonical momenta, the alternating form pulled back to the constrained section, area and the joint law including the cosine normaliser. |
| §§1–2, matching | [Matching](Lean/Matching.lean), [Boundary](Lean/Boundary.lean) prove recovery, local existence, constraint propagation, sign change, germ uniqueness, time reversal, energy estimates, the survival inequality and the strict exit on the first descent. |
| §§2, 7, spacetime | [GeodesicConnection](Lean/GeodesicConnection.lean), [Curvature](Lean/Curvature.lean), [CurvatureCommutator](Lean/CurvatureCommutator.lean), [Einstein](Lean/Einstein.lean) construct the connection and its uniqueness, derive the curvature and its commutator formula, contract in adapted orthonormal frames, and prove `Matching.einstein_scalar_iff`. [BoundaryGeometry](Lean/BoundaryGeometry.lean) gives the two boundary forms and incoming directions. |
| §7, length and past limit | [BGV](Lean/BGV.lean), [GeodesicExpansion](Lean/GeodesicExpansion.lean) derive the parameter weights and slowness identity, the measured rate and its reversal, the average bound and the unique crossing on the complete patch. Read `Geodesics.PastLimit` and `Matching.LongHistory.past_limit` for the quantifiers. |
| §§7–8, full geodesics | [GlobalFlow](Lean/GlobalFlow.lean), [Geodesics](Lean/Geodesics.lean), [GeodesicVariation](Lean/GeodesicVariation.lean), [GeodesicPatch](Lean/GeodesicPatch.lean) prove extension by compact bounds, conservation of norm and momentum, the projected Euler–Lagrange equations and unique global extension for arbitrary tangent data. This includes spacelike geodesics with turning points. |
| §8, construction | [Continuation](Lean/Continuation.lean), [Exit](Lean/Exit.lean), [Complete](Lean/Complete.lean), [Energy](Lean/Energy.lean) give forward continuation under the threshold, the long acceleration estimate, two outward exits, the global solution and the two limiting energies. |
| §8, probability | [Positive](Lean/Positive.lean), [Estimate](Lean/Estimate.lean), [Events](Lean/Events.lean), [Intervals](Lean/Intervals.lean), [ExitLaw](Lean/ExitLaw.lean) prove openness and bound (18), Borel measurability of the larger event, its positive mass, complete histories with strict deceleration intervals, and the conditional area formula (19). |
| §9, limitation | [Conditioning](Lean/Conditioning.lean) and [Tails](Lean/Tails.lean) verify the normalised measures, threshold equivalence away from the null axes, exact conditional tails and strict discrepancy. |

## Model inputs, written arguments and limits

**One-field spacetime.** The formal spacetime is realised as the product of the time axis and the unit sphere in Euclidean four-space, with tangent vectors orthogonal to the spatial radius and the specified warped metric. The code uses this concrete description of the tangent spaces. The metric, scalar stress tensor, Einstein and Klein–Gordon equations, homogeneous Lagrangian, unit sphere volume convention W = 2π² and canonical phase-space form define the model. The reduction of those equations and the pullback of that form are checked. A derivation of the homogeneous action from the full gravitational action or a derivation of the field equations by variation of unrestricted metrics is outside the claim. The periodic field uses a real lift with a half-open fundamental interval and an explicit periodisation theorem.

**Several-field spacetime.** The formal statement takes the reduced closed equations (1) and (6) and the canonical momentum convention as model data. The construction checks coordinate changes, the field-space connection, reconstruction of the constrained local solution and the cotangent Jacobian. The derivation from the four-dimensional metric and matter stress tensor, the interpretation of the two boundary forms and the multi-component homogeneous Lagrangian in §2 are written arguments in this dimension. A separate formal proof of these spacetime and variational identifications for a general target would be needed for an end-to-end tensor-level statement. The atlas and measurable frame give concrete representatives for the field and cotangent data. No identification with a separate abstract bundle library is claimed.

**What the checks establish.** There are no postponed proof obligations in the stated Lean endpoints. The proposed physical postulate, the choice of marked ensemble and the unit sphere convention are not consequences of a kernel check. The results assert no general several-field exit or completeness theorem, no universal law on whole histories, no prediction for perturbations and no thermalisation or quantum-gravity model. The paper makes no claim of priority or independent peer review.

## Verification on the Mac

The union contains 55 one-field modules and 47 several-field modules with 14 identical files in common. The 88 distinct inputs are unchanged. [Unified](Lean/Unified.lean) imports both entry points and adds five public theorems about the common postulate. No earlier archive or manuscript is replaced.

| Transcript | Project modules built | Project modules replayed | Public theorem declarations audited |
|---|---:|---:|---:|
| [Both original developments](Checks/replay-sources.log) | 88 | 88 | 753 |
| [Common comparison and all imports](Checks/replay-unified.log) | 89 | 1 | 758 |

The build and theorem counts overlap. The replay targets are disjoint. Each of the **89** project modules was a target of `leanchecker --verbose` over its imports, covering private lemmas as well. The clean builds used fresh temporary output directories, one thread per Lean process and a maximum of two concurrent checker processes. Each recorded source digest agrees with the corresponding file here. The [transcript audit](Checks/audit.py) verifies the recorded digests, target coverage and public theorem reports. Its [result](Checks/audit.log) is included.

The second `#print axioms` run covered **758 distinct public theorem declarations**. The only reported dependencies were `propext`, `Classical.choice` and `Quot.sound`. The build rejects Lean warnings and scans the project for placeholder proofs, added axioms, unsafe declarations and native decision shortcuts. Mathlib and its dependencies were already built. The checks replay the project over these imports.

The two independent symbolic scripts were also rerun. The [one-field checks](Checks/circle.py) gave [44 passes](Checks/circle.log) including a conservative witness for N = 60. The [several-field checks](Checks/multi.py) gave [23 passes covering 39 scalar components](Checks/multi.log), including a curved two-dimensional metric and a rotating frame. The scripts retain their original descriptions. These identities supplement the proof. No numerical trajectory integration enters the result.

## Reproduction

The local run used Darwin arm64, Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and its prebuilt Lake dependencies. The exact checks used Python 3.12.16 and SymPy 1.14.0. Tectonic 0.17.0 with cached resources built the manuscript. All 14 pages were rendered and inspected.

Run these commands in the extracted directory on the original Mac. The first two check the archive and transcripts. The third performs the full clean build and kernel replay in a single run. The remaining commands repeat the symbolic calculations and regenerate the PDF in a separate directory.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B Checks/audit.py
python3 Checks/replay.py
"$HOME/ATG-Research-Tools-20261226/python-research/bin/python3" Checks/circle.py
"$HOME/ATG-Research-Tools-20261226/python-research/bin/python3" Checks/multi.py
mkdir -p build
tectonic -C --keep-logs -o build Paper.tex
```

To repeat the exact two replay batches separately, use `python3 Checks/replay.py sources` and `python3 Checks/replay.py Unified`. On a different installation set `PC_LEAN_BIN` to the folder containing `lean` and `leanchecker` and `PC_PACKAGES` to the Lake packages directory containing the pinned Mathlib checkout and compiled sibling packages. Python 3.10 or later suffices for the replay and transcript scripts. The package includes the project sources and [replay driver](Checks/replay.py). It relies on the external Lean installation, compiled library cache, Python, SymPy and TeX resources.

## Provenance

The author’s original 15-page manuscript is kept separately. Its SHA-256 digest is `2b8a330d1710e82c0046c7199781c72f7f2ca0b330a9efb52a90bca5b69a8153`. The two prior private archives remain separate. Their SHA-256 digests are `d62a692f4fd10adde952beceffc1530702fcd64c7bdad7aac7348d96a83719d5` for the one-field package and `30d0d00102ae174782e85d8028197dcbe0686c28965fdf927ed3926c8656c8c4` for the several-field package.

The [pinned BB84 manuscript](https://github.com/alirezmota-zo/bb84-one-way-key-distillation/blob/32535aabb42b4a655d7f090e3c9280d10cac4958/exact-rate-922-2026-12-29/Paper.tex) served as the layout reference. Section 9 discusses the relationship to prior work, including [Chen’s PC-6472 submission](https://github.com/TianyuCodings/physics-commons-solutions/blob/ddd205621a0bf484059429d48c0e56734b00478b/PC-006472/submission/SOLUTION.md). The paper and proof files are a private standalone project.
