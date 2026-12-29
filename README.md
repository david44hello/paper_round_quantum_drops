# Quantum Particles Can Form One Round Drop by Themselves, with the Surface Tension of van der Waals

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/QSSKS.GFCFS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25735202  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25661062  
**Hexagon Math:** https://hexagonmath.org/2612.08949

## Abstract

Why is a large drop round? We answer this question for N identical quantum particles, bosons or fermions, in two or more dimensions, without a container. They have a hard core and a weak pair attraction of Kac type with a long but finite range. The attraction depends only on the distance, and its strength is its integral over space. For almost every large enough strength, the ground state energy is a bulk term proportional to N plus a surface term, which was known only up to constant factors. We prove that the surface term is, up to any given relative error, the surface energy of one round ball of N particles at the bulk density, if the range is long enough and the drop is large compared with the range. The surface tension is that of van der Waals theory, given by a one-dimensional variational problem. Under the same conditions, in every state whose energy exceeds the lowest one by at most a small fraction of the surface term, the positions of the particles form one round drop with probability close to one: their density, averaged over a small fraction of the range, is that of one uniform ball up to a small error. There is also a bound cluster of almost N particles. If the attraction depends on the direction, the ball is replaced by a Wulff shape. The proof starts from the Schrödinger equation, compares a cluster with matter glued together from independent copies of itself, and thus reduces the question to a variational problem for the density.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_round_quantum_drops/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32).

This repository contains conditional Lean 4 proofs for [version 1 of the paper](https://doi.org/10.5281/zenodo.25661063). The three main results have the same statements and numbers in versions 2 and 3. The argument treats a quantum gas with a hard core and a long-range attraction. It estimates the excess above the bulk energy, identifies the shape of near-minimizing states and finds a bound cluster with nearly the prescribed number of particles.

The three conclusions follow from the model conditions and cited external inputs. These include the interface results of Alberti and Bellettini, the quantitative Wulff inequality of Figalli, Maggi and Pratelli, and the thermodynamic and finite-volume quantum estimates and their applications to the states detailed in the Lean folder. The bound cluster result also uses local Rellich compactness. These inputs are explicit hypotheses and are not proved here.

The [lean folder](lean/README.md) contains the proofs, their assumptions and the comparison files. Its reading guide explains their relation to the paper.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_round_quantum_drops/

## Contents

- `paper/round_quantum_drops_v3.pdf`: the paper (v3, 27 pages).
- `paper/round_quantum_drops_v3.tex`: its LaTeX source.
- `paper/fig_energy.pdf, paper/fig_shape.pdf, paper/fig_idea.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files (`lean/`, prior to `v3`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New files added from `v3` on (`lean/README.md`) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1.01/SHA256SUMS.txt) (207 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 00:46:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981764** (`2026-12-27 00:49:54 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:15:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981705** (`2026-12-26 16:40:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 02:18:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981780** (`2026-12-27 02:36:01 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:05:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
