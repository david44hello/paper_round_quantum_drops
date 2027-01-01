<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All three main results are proved given cited results from the literature and the finite-volume hypotheses listed below. The bound-state conclusion is in variational form. The inputs are named hypotheses of the Lean theorems. No custom axiom is added to Lean's three standard axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs | passed |
| nanoda | An independent proof checker accepted the exported proofs of the three main results | passed |
| Comparator | The three proved theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_round_quantum_drops/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Quantum Particles Can Form One Round Drop without a Container, with the Surface Tension of van der Waals

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_round_quantum_drops). The [version 1 preprint](https://doi.org/10.5281/zenodo.25661063) fixes the numbering.

## Results

Fix identical bosons or fermions with a positive finite number of spin values and kinetic coefficient K > 0 in dimension d ≥ 2 at zero temperature. Almost surely every pair of particles is at least one unit apart. The short force is even and measurable, bounded and nonnegative outside the core, and zero at distances at least r for some r ≥ 1. The attractive kernel is nonnegative, even, bounded, measurable, continuous almost everywhere, zero outside [−1,1]ᵈ and has integral one. Fix a positive strength α for which a(s)/s − αs/2 has negative minimum μ and the excess a(s) − αs²/2 − μs has the two zero wells specified in Section 1, including (1.4).

**For the energy, probability and binding estimates** the thresholds are chosen after the accuracy parameters. The inverse range satisfies 0 < γ ≤ γ₀ and the particle number satisfies N ≥ V₀ γ⁻ᵈ. Write p = (d−1)/d.

- **Theorem 1.1** gives upper and lower bounds on E(N) − μγ N for each relative error ε > 0 around κ (N/ρ₂)ᵖ / γ. Here μγ denotes the limiting bulk energy per particle at fixed inverse range γ, ρ₂ the positive well density and κ the dimension d times the d-th root of the Wulff body’s volume.
- **Theorem 1.2** fixes any averaging width h > 0 in range units and tolerance η > 0. For a suitable ε > 0 every state with convergent mean energy at most E(N) + ε Nᵖ / γ has the following property. Except on a set of outer probability at most η, some translation of the Wulff drop at density ρ₂ approximates the measured density in L¹ to within η γᵈN. Both densities have mass γᵈN in the scaled coordinates y = γx, and the averaging cube has physical side h/γ. Separately, for a radial kernel, every target of positive scaled mass V is a Euclidean ball for every center.
- **Corollary 1.3** fixes 0 < η < 1/2. A split with each part at least ηN costs at least c Nᵖ / γ for some c > 0. For some integer k in [(1−η)N,N] every nontrivial split costs strictly positive energy. There is a normalized minimizer of the internal form at E(k). This is the variational formulation of a bound cluster. The count k can depend on N, γ and η.

Read the [three proofs](RoundDrops/Paper/Statements.lean) with the [definitions](RoundDrops/RegistryDefinitions.lean). The [claim map](CLAIM_MAP.tsv) identifies supporting results used in modified forms.

## Assumptions and scope

All three proofs use the following explicit inputs in addition to the model conditions. They include cited results, state identities and block estimates in the form used by the Lean proofs. Some applications of the companion lemmas in Sections 3 and 4 are explicit assumptions. The positive-pressure comparison provides an alternate proof of the variance estimate in Lemma 4.1. They are theorem parameters and are not proved here.

- `ProfileTheorems` and `CubeLimit` give the two-phase profile results, compactness and the lower bound on open cubes from Alberti and Bellettini, [Part I](https://doi.org/10.1007/s002080050159) and [Part II](https://doi.org/10.1017/S0956792598003453).
- `QuantitativeWulff` gives the anisotropic isoperimetric inequality, its equality case and the asymmetry estimate of [Figalli, Maggi and Pratelli](https://doi.org/10.1007/s00222-010-0261-z).
- `Coarse`, `Dilute` and `CanonicalLimit` give (1.5), the low-density limit and the Dirichlet energy limit along sequences below close packing from the [companion paper](https://doi.org/10.5281/zenodo.25657239). The canonical limit identifies the energy per volume without attraction with the Legendre dual of the corresponding pressure.
- `TranslatedPartition` assumes observable data from the translated torus experiment for a normalized wave of positive particle count supported in a bounded cube, including the use of the wave’s scaled excess energy as an allowance, the joint block observations, the single-block packing and payment inequalities and the relative energy bound, restriction by particle count and thinning of a block, the individual wall estimates of companion Lemmas 7.6 and 7.8 with Remark 7.15, the dense-block moment and false-label bounds, the gluing inequality and the vanishing pressure limit. The shift is recorded without requiring a specific law. The hypothesis includes μγ ≤ 0 and, for each k > 0 at the selected scales, |p| + |μγ − μ| ≤ k for the pair-error parameter p.
- `GroundProjections` assumes finite-volume pressure and dense-phase estimates including the companion's (7.5), restriction and corridor data, and the binary product rule for adding one normalized fixed-number wave in an unused inner block. The new wave is normalized on a region at distance at least one from the old recorded region, with zero short force between the two regions. The old record need not identify its region with the support of a realizing state. For each tolerance t > 0, at the selected scales and for all sufficiently small positive x, the potential μγ + x is nonpositive and differs from μ by at most t. The energy arrays satisfy a common row identity across blocks at the chosen chemical potential. In the physical application each row represents the expected contribution of H − μN per uncollared block volume. The corridor hypotheses assign a volume estimate to each affected block. This block set may include more than the inner boundary. The hypotheses bound the signed kinetic-energy change per block volume from above by a constant times the sum of those estimates divided by one block volume. Each estimate is at most 2ᵈ times a count of points in a boundary strip with pair distances at least one. The attraction lost per removed particle has a common upper bound. Lean bounds this count and assembles the finite product one block at a time.

Corollary 1.3 additionally takes `QuantumVDW.Published.Rellich`, local compactness for bounded sequences in the first Sobolev space with finitely many complex components.

The [reading guide](WHAT_TO_READ.md) describes the translation of these hypotheses. Lean derives the preliminary mass bound from the measured counts and individual block inequalities. It sums the estimates on individual walls and proves the cut comparison. In particular the energy allowance for the translated wave, the application of sector bounds at positive-weight observations, invariance of the grand-canonical block contributions and the individual attraction debit are inputs. The library does not construct the assumed torus data from microscopic states or prove the assertion about almost every attraction strength cited in the introduction. It treats states as countable mixtures of normalized waves and uses the internal quadratic form for the spectral conclusion. The examples verify the model conditions for both statistics in dimension three with two spin values. They leave the listed hypotheses open.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Python 3 and Bash. The toolchain and Mathlib are pinned to 4.37.1. In this folder run

```bash
./scripts/check.sh
```

A successful run ends with `PASS Build, source scan and mapped declaration audit.` The audit allows only Lean's three standard axioms. The named hypotheses are theorem arguments, so they do not appear in the axiom reports.

For the three declarations and the independent comparison of proof and statement, run

```bash
lake env lean PrintAxioms.lean
lake build RegistryChallenge RegistrySolution
lake comparator --config=comparator.json
```

The comparison template in `RegistryChallenge.lean` intentionally leaves three proofs open. `RegistrySolution.lean` imports the proof library.

Copyright (C) Dave Goel 2026–now. New material is licensed under [CC-BY-NC-SA-4.0](../LICENSE). Earlier material retains its Apache 2.0 terms as described in [NOTICE](../NOTICE).
