# Quantum Particles Can Form One Round Drop without a Container, with the Surface Tension of van der Waals

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/QSSKS.GFCFS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25673302  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25661062

## Abstract

We consider N identical quantum particles, bosons or fermions, in the whole space of d ≥ 2 dimensions, without a container. They have a hard core and a weak attractive pair force that depends only on the distance and has a long but finite range R, and they are described by the Schrödinger equation. If the attraction is strong enough (its strength is its integral over the space), then for almost every strength they hold together at a positive density, provided that R is large enough, depending on the strength. A recent paper of ours shows that for large R and N ≥ R^d their lowest energy is a volume term proportional to N plus a surface term between two constants times R N^((d−1)/d). We determine the surface term and the shape of the clusters. For each given accuracy the following holds if R and N/R^d are large enough, depending on the accuracy and on the strength. The surface term is the energy of the surface of a round ball that contains N particles at the density of the matter, and the energy per area is the surface tension that the theory of van der Waals gives, R times the minimum of a variational problem in one dimension. In every state of N particles whose energy is close enough to the lowest one the particles form one round drop: with a probability close to one the density, averaged over a small fraction of the range, is nearly constant in one ball and nearly zero outside of it, except on a small part of the volume. If the attraction depends also on the direction, then the surface tension may depend on it, too, and in general the ball is replaced by the body of Wulff that belongs to this surface tension. For R and N as above there is also a bound cluster with almost N particles, and to divide a cluster into two large parts costs an energy of the order of its surface. Nothing is assumed about the structure of the matter in the drop. It may be superfluid, normal or crystalline. The proof compares a cluster with matter that is glued together from pieces of independent copies of the cluster, and so it reduces the Schrödinger equation of N particles to a variational problem for the density alone.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_round_quantum_drops/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32).

This repository contains conditional Lean 4 proofs for [version 1 of the paper](https://doi.org/10.5281/zenodo.25661063) (identical mathematics in version 2). The argument treats a quantum gas with a hard core and a long-range attraction. It estimates the excess above the bulk energy, identifies the shape of near-minimizing states and finds a bound cluster with nearly the prescribed number of particles.

The three conclusions follow from the model conditions and cited external inputs. These include the interface results of Alberti and Bellettini, the quantitative Wulff inequality of Figalli, Maggi and Pratelli, and the thermodynamic and finite-volume quantum estimates and their applications to the states detailed in the Lean folder. The bound cluster result also uses local Rellich compactness. These inputs are explicit hypotheses and are not proved here.

The [lean folder](lean/README.md) contains the proofs, their assumptions and the comparison files. Its reading guide explains their relation to the paper.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_round_quantum_drops/

## Contents

- `paper/round_quantum_drops_v2.pdf`: the paper (v2, 22 pages).
- `paper/round_quantum_drops_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1.01/SHA256SUMS.txt) (207 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 00:46:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981764** (`2026-12-27 00:49:54 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:15:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981705** (`2026-12-26 16:40:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_round_quantum_drops/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 02:18:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981780** (`2026-12-27 02:36:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
