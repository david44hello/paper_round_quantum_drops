# Quantum Particles Can Form One Round Drop without a Container, with the Surface Tension of van der Waals

Dave Goel

This repository contains conditional Lean 4 proofs for [version 1 of the paper](https://doi.org/10.5281/zenodo.25661063). The argument treats a quantum gas with a hard core and a long-range attraction. It estimates the excess above the bulk energy, identifies the shape of near-minimizing states and finds a bound cluster with nearly the prescribed number of particles.

The three conclusions follow from the model conditions and cited external inputs. These include the interface results of Alberti and Bellettini, the quantitative Wulff inequality of Figalli, Maggi and Pratelli, and the thermodynamic and finite-volume quantum estimates and their applications to the states detailed in the Lean folder. The bound cluster result also uses local Rellich compactness. These inputs are explicit hypotheses and are not proved here.

## What is in this repository

The [lean folder](lean/README.md) contains the proofs, their assumptions and the comparison files. Its reading guide explains their relation to the paper.

## Checking the proofs

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. New material is licensed under [CC-BY-NC-SA-4.0](LICENSE). Earlier material retains its Apache 2.0 terms as described in [NOTICE](NOTICE).
