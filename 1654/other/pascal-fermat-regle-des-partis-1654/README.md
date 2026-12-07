# Lettre de Pascal à Fermat (24 août 1654) — Règle des partis

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Blaise Pascal's letter of 24 August 1654 to Pierre de Fermat on the Problem of Points (*règle des partis*).

## Source & Attribution

- **Source:** Blaise Pascal, *Lettre de Pascal à Fermat (24 août 1654)* (*Œuvres de Blaise Pascal*, Brunschvicg–Boutroux ed., Hachette, 1908, Tome III, pp. 399–412) — <https://fr.wikisource.org/wiki/%C5%92uvres_de_Blaise_Pascal/Lettre_de_Pascal_%C3%A0_Fermat_(24_ao%C3%BBt_1654)>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `Papers.pascal_fermat_regle_des_partis_1654.winners_nonempty_of_ge_horizon`
- `Papers.pascal_fermat_regle_des_partis_1654.no_double_win_iff`
- `Papers.pascal_fermat_regle_des_partis_1654.no_double_win_horizon_iff_three_or_more`
- `Papers.pascal_fermat_regle_des_partis_1654.pascalShare_sum_eq_one`
- `Papers.pascal_fermat_regle_des_partis_1654.pascalShare_unique`
- `Papers.pascal_fermat_regle_des_partis_1654.naturalShare_eq_pascalShare`
- `Papers.pascal_fermat_regle_des_partis_1654.roberval_horizon_independence`
- `Papers.pascal_fermat_regle_des_partis_1654.feignedRec_eq_feignedShare`
- `Papers.pascal_fermat_regle_des_partis_1654.methods_agree_of_no_double_win`
- `Papers.pascal_fermat_regle_des_partis_1654.two_player_all_methods_agree`
- `Papers.pascal_fermat_regle_des_partis_1654.two_player_binomial_formula`
- `Papers.pascal_fermat_regle_des_partis_1654.example_two_players_shares`
- `Papers.pascal_fermat_regle_des_partis_1654.example_three_players_naive_counts`
- `Papers.pascal_fermat_regle_des_partis_1654.example_three_players_feigned_breakdown`
- `Papers.pascal_fermat_regle_des_partis_1654.example_three_players_feigned_shares`
- `Papers.pascal_fermat_regle_des_partis_1654.example_three_players_natural_shares`
- `Papers.pascal_fermat_regle_des_partis_1654.pascal_refutation_three_players`
- `Papers.pascal_fermat_regle_des_partis_1654.example_three_players_112_agreement`
- `Papers.pascal_fermat_regle_des_partis_1654.example_three_players_112_double_win_exists`

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

In the closing three-player example `(1, 1, 2)` (decision horizon `N = 2`), Pascal's letter states that the feigned and natural divisions agree (`(4/9, 4/9, 1/9)`) because `2` rounds are insufficient for two players to reach their targets. While the equality of shares holds (`example_three_players_112_agreement`), double wins do occur on `ab` and `ba` (`example_three_players_112_double_win_exists`, matching `no_double_win_horizon_iff_three_or_more`), so the agreement stems from symmetry between the first two players rather than impossibility of double wins.
