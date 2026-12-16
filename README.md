# Almost linear heat smoothing on the Hamming cube for exponents at least two

**Bart Cortooms** · [ORCID 0009-0008-6990-7790](https://orcid.org/0009-0008-6990-7790)

[Challenge.lean](Challenge.lean) contains the five claims. It imports only mathlib. [Solution.lean](Solution.lean) proves the same declarations, and [comparator.json](comparator.json) lists all five. Each intentional proof hole in the Challenge marks one statement for comparison.

## What the estimates say

On the uniform sign cube, let $D$ multiply the Walsh character indexed by $S$ by $|S|$. A $d$-tail has zero Fourier coefficients whenever $|S|<d$. Set

$$
L(d)=1+\lfloor\log_2 d\rfloor,\qquad
c=\frac{(p-1)d}{256 p^2 L(d)^2}.
$$

For every finite real $p\ge 2$ and integer $d\ge 1$, the following are the five claims in order. All norms are for uniform probability.

1. **MathlibHeatBound** gives $\|e^{-tD} f\|_p\le e^{-ct}\|f\|_p$ at every $t\ge 0$ for real $d$-tails.
2. **GeneratorBound** gives $\|Df\|_p\ge c\|f\|_p$ for the same functions.
3. **PairingBound** gives $\mathbb E[|f|^{p-2}f Df]\ge c\,\mathbb E|f|^p$. The factor $f$ makes the integrand zero at a zero of $f$, also when $p=2$.
4. **HilbertHeatBound** gives the first estimate for functions into any real inner product space.
5. **HilbertGeneratorBound** gives the second in those spaces.

The coefficient grows almost linearly with the order excluded by the tail condition. The logarithmic loss remains. There is no dimension factor or multiplicative prefactor in the heat estimate. The conjectured linear rate is open in the accompanying paper. No independent confirmation of novelty is claimed.

Each assignment has mass $2^{-n}$. The bit `true` denotes −1. All functions on this finite cube are measurable. Degrees above the dimension are allowed, in which case every coefficient must vanish. This includes the empty cube for $d\ge1$. The heat estimate is equality at time zero. Vector coefficients use finite sums so no completeness assumption is needed. A complex Hilbert space can be viewed as real. The Challenge has no separate complex declaration and does not include the vector pairing in equation (1).

## Source and production

This is a port of [the original Lean 4.28.0 formalization](https://github.com/bartcortooms/math-papers/tree/d81e523fa68418adc66523a182347d0db10e14bd/heat-smoothing) that accompanied the first presentation of this result. The mathematical source is [Theorem 1 of the paper, equations (1) and (2)](https://github.com/bartcortooms/math-papers/blob/d81e523fa68418adc66523a182347d0db10e14bd/heat-smoothing/heat.pdf). The proof uses the paper’s erasure and signed thinning estimates. It derives the generator pairing by a limit of noise correlations and uses finite rotation averages for the vector results. The alternative proof in §6 and the upper bounds in §7 remain outside the development.

AI systems produced most of the proofs, code and text under Bart Cortooms’s direction. The paper describes independent AI readings of the original proofs. Codex ported the modules and wrote the five comparison statements and bridges. No external human peer review of the alignment is claimed. [formalization.yaml](formalization.yaml) records the source, production and scope. This repository is licensed under [Apache-2.0](LICENSE). The linked paper has its own CC BY 4.0 licence.

## Proof directory

The map below follows the paper. All modules are in [HeatSmoothing/](HeatSmoothing/). [HeatSmoothing.lean](HeatSmoothing.lean) collects the audits, including the two extensions outside the Challenge. The product theorem assumes an abstract law of sample arrays. The additional identification with general product measures is a paper argument in [Product.md](Product.md).

## Statements

- [StandardStatement.lean](HeatSmoothing/StandardStatement.lean) — Theorem 1 (2), written out using finite sums and real p-th roots. This is the intermediate finite-sum statement.
- [MathlibStatement.lean](HeatSmoothing/MathlibStatement.lean) — The same scalar estimate with uniform probability, integrals and mathlib’s `eLpNorm`.
- [ExpectedHeat.lean](HeatSmoothing/ExpectedHeat.lean) — The cube, signed powers, the homogeneous energy inequality (3), the p-th power of the heat bound (2) and the separate small-time estimate.
- [ExpectedGenerator.lean](HeatSmoothing/ExpectedGenerator.lean) — The scalar pairing (1) and generator norm bound (2).
- [ExpectedHilbert.lean](HeatSmoothing/ExpectedHilbert.lean) — Heat and generator estimates (2) for real inner product spaces.
- [ExpectedThinning.lean](HeatSmoothing/ExpectedThinning.lean) — Lemma 3 and the stronger weighted induction statement.
- [ExpectedProduct.lean](HeatSmoothing/ExpectedProduct.lean) — Product hypotheses and estimates. Start at `Coordinates` for the scalar and Hilbert conclusions.

The energy theorem here is a **weak inequality** for arbitrary normalization, including the zero function. The strict normalized inequality in the paper implies it. The weak form suffices for (1) and (2). Lean proves the pairing (1) for real scalars. It proves both inequalities in (2) for real inner product spaces by finite rotation averages in place of the Gaussian argument. The vector pairing in (1) is outside the formal statements.

## Proof map

### §1. Notation and multipliers

- [Fourier.lean](HeatSmoothing/Fourier.lean) — Identify the cube mean with mathlib’s expectation, then prove Walsh orthogonality, inversion and Parseval.
- [Noise.lean](HeatSmoothing/Noise.lean) — Compute the noise kernel, its Dirichlet form and the contraction used in §§2 and 4.

### §2. Erasure, Lemma 2

- [Weights.lean](HeatSmoothing/Weights.lean) — Evaluate the independent subset weights and their generating functions.
- [Restrict.lean](HeatSmoothing/Restrict.lean) — Compute the Fourier expansion after restriction to one subcube.
- [Bonami.lean](HeatSmoothing/Bonami.lean) — Prove the fourth moment inequality used in (4).
- [Erasure.lean](HeatSmoothing/Erasure.lean) — Average over restrictions to obtain the generating function estimate (5).

### §3. Thinning, Lemma 3

- [Thin.lean](HeatSmoothing/Thin.lean) — Propagate an initial exponential bound through binomial thinning and read out the constant coefficient.
- [Link.lean](HeatSmoothing/Link.lean) — Combine erasure with thinning to obtain (6).

### §4. From two points to the energy estimate

- [TwoPoint.lean](HeatSmoothing/TwoPoint.lean) — Prove the upper comparison in (7), used in erasure and the projection argument.
- [Lower.lean](HeatSmoothing/Lower.lean) — Prove the lower comparison in (7), used for the generator.
- [Project.lean](HeatSmoothing/Project.lean) — Estimate the error from discarding high levels and prove the near-pairing bound (8).
- [Final.lean](HeatSmoothing/Final.lean) — Choose the dyadic cutoff, derive the contradiction at low energy and rescale to `energyBound`.

### §5. Pairing, heat and Hilbert estimates

- [Pairing.lean](HeatSmoothing/Pairing.lean) — Pass from the two-point inequality to a generator pairing by differentiating a scalar noise correlation.
- [HeatFlow.lean](HeatSmoothing/HeatFlow.lean) — Differentiate the moment along the heat flow and integrate the resulting inequality.
- [Generator.lean](HeatSmoothing/Generator.lean) — Deduce (1) and the norm lower bound in (2).
- [Rotation.lean](HeatSmoothing/Rotation.lean) — Construct finite rotation averages on the sphere and improve a common lower bound using a net.
- [Average.lean](HeatSmoothing/Average.lean) — Approximate a positive constant on the sphere and transfer scalar comparisons to sums of norm powers.
- [Hilbert.lean](HeatSmoothing/Hilbert.lean) — Commute projection with the multipliers and deduce both Hilbert inequalities.
- [Bridge.lean](HeatSmoothing/Bridge.lean) — Take p-th roots of the scalar moment bound and simplify the rate.
- [BridgeAudit.lean](HeatSmoothing/BridgeAudit.lean) — Check the type and axioms of `standardHeatBound`.
- [MathlibBridge.lean](HeatSmoothing/MathlibBridge.lean) — Compute the uniform integral and extended norm to convert the finite-sum result.
- [MathlibAudit.lean](HeatSmoothing/MathlibAudit.lean) — Check the type and axioms of `mathlibHeatBound`.

### §8. Time-dependent extension

- [TimeTest.lean](HeatSmoothing/TimeTest.lean) — Test the output of a short heat step against its normalized signed power.
- [TimeParams.lean](HeatSmoothing/TimeParams.lean) — Choose the time step and compare the time and degree logarithms.
- [TimePeak.lean](HeatSmoothing/TimePeak.lean) — Bound the energy at a maximum of a weighted moment and test the left derivative.
- [SmallTime.lean](HeatSmoothing/SmallTime.lean) — Combine the degree regimes for the time-dependent cube estimate.

### §8. [Product extension](Product.md)

- [AffineMass.lean](HeatSmoothing/AffineMass.lean) — Bound the absolute coefficient mass after changing the center of the polynomial.
- [AffineThin.lean](HeatSmoothing/AffineThin.lean) — Feed the shifted initial bound into the common thinning induction.
- [BlockErase.lean](HeatSmoothing/BlockErase.lean) — Prove the erasure estimate when a coordinate is selected by a block of bits.
- [ReplicaMean.lean](HeatSmoothing/ReplicaMean.lean) — Give the algebra of integrable observations and their expected pairings.
- [ReplicaErase.lean](HeatSmoothing/ReplicaErase.lean) — Average the block erasure estimate over independent sample arrays.
- [ReplicaThin.lean](HeatSmoothing/ReplicaThin.lean) — Apply shifted thinning to the averaged generating polynomial.
- [ReplicaParams.lean](HeatSmoothing/ReplicaParams.lean) — Verify the product cutoffs and constants in both degree regimes.
- [ReplicaGap.lean](HeatSmoothing/ReplicaGap.lean) — Compare a restriction error to a signed-power gap.
- [ReplicaProject.lean](HeatSmoothing/ReplicaProject.lean) — Estimate the discarded part of the projected signed power.
- [ReplicaCompare.lean](HeatSmoothing/ReplicaCompare.lean) — Combine the block gap and projection estimates into a lower bound for the test.
- [ProductEnergy.lean](HeatSmoothing/ProductEnergy.lean) — Compare that lower bound with thinning to obtain the product energy estimate.
- [Slots.lean](HeatSmoothing/Slots.lean) — Describe uniform choices among four slots and compute their coincidence probability.
- [SlotPair.lean](HeatSmoothing/SlotPair.lean) — Convert slot coincidences to the block covariance identity.
- [ProductModel.lean](HeatSmoothing/ProductModel.lean) — Assemble the level model from centered subset projections.
- [Decompose.lean](HeatSmoothing/Decompose.lean) — Construct the subset projections recursively from coordinate averages.
- [CoordinateLift.lean](HeatSmoothing/CoordinateLift.lean) — Verify the decomposition, generator and heat identities for those projections.
- [ProductPair.lean](HeatSmoothing/ProductPair.lean) — Deduce the product pairing inequality.
- [ProductNorm.lean](HeatSmoothing/ProductNorm.lean) — Use Young’s inequality to pass to the generator norm.
- [ProductCurve.lean](HeatSmoothing/ProductCurve.lean) — Prove continuity of the moment and differentiate fixed scalar tests.
- [ProductFlow.lean](HeatSmoothing/ProductFlow.lean) — Compare a supporting test at a maximum with the weighted moment to get heat decay.
- [ProductRotate.lean](HeatSmoothing/ProductRotate.lean) — Transfer the sphere approximation through expectation in finite dimension.
- [ProductHilbert.lean](HeatSmoothing/ProductHilbert.lean) — Approximate by finite-dimensional projections and obtain the Hilbert estimates.
- [Products.lean](HeatSmoothing/Products.lean) — Combine the coordinate construction and both product theorems.
- [ExtensionAudit.lean](HeatSmoothing/ExtensionAudit.lean) — Check the energy, heat, generator, pairing, Hilbert, small-time and product declarations.

## How to check

Use the release in `lean-toolchain` (Lean 4.37.0), the committed manifests and a Linux environment with Git, Python 3, Ruby and bubblewrap. The mathlib revision is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Run these commands in the repository root.

```bash
export LEAN_NUM_THREADS=1
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The template script runs `lake comparator` with the toolchain’s NanoDa and con-ron checkers. It creates a temporary configuration, leaving the submitted file unchanged. Only propositional extensionality, classical choice and quotient soundness are permitted. Expect five deliberate `sorry` warnings in the Challenge. There are no holes in the proofs.

The API documentation uses the nested manifest and shares the dependency tree. In a local checkout without a Git remote, use file links.

```bash
(cd docbuild && DOCGEN_SRC=file DISABLE_EQUATIONS=1 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build HeatSmoothing:docs)
```

CI uses `DOCGEN_SRC=github` to link to the public source. See the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) for what the checks establish.

Local checks do not register a result. Registration is a separate action by an authorized maintainer through the [Palomar submission form](https://submit.palomar-registry.org/).
