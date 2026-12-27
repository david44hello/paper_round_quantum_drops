# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 16 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RoundDrops.BathGrid.Bath.Cleared.kinetic_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.BathGrid.Bath.Cleared.tensor` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Cut.comparison` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Cut.sparse_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.Measurement.Account.lower` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.Reading.high_mass` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.box_interval` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.chemical_minimum` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.compact_piece` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.comparison_from_partition` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.corollary_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.density_proposition` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.exact_cubes` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.fill_from_projections` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.partition_estimate` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.polytope_trial` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.preactivation_mass` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.radial_area` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.random_shape` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.reference_trial` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.round_wulff` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.sector_price` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.small_mass` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.small_pieces` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.strong_attraction` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.tension_radial` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Model.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.Published.Baths.bulk_moment` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RoundDrops.radial_example` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
