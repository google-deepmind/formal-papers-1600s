# Traité du triangle arithmétique

> This formalization is of the specific edition of the work recorded in [`formalization.yaml`](formalization.yaml). Other editions, translations, or subsequent revisions may differ. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Blaise Pascal's *Traité du triangle arithmétique* (1654, published posthumously 1665; Brunschvicg–Boutroux edition, Hachette, Tome III, pp. 433–503, `LicenseRef-PublicDomain`).

## Source & Attribution

- **Source:** Blaise Pascal, *Traité du triangle arithmétique* (printed 1654, published Guillaume Desprez, Paris, 1665; *Œuvres de Blaise Pascal*, Brunschvicg–Boutroux ed., Hachette, 1908, Tome III, pp. 433–503) — <https://fr.wikisource.org/wiki/Trait%C3%A9_du_triangle_arithm%C3%A9tique>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Scope & Main Results

All definitions, lemmas, consequences, propositions, and problems across the treatise and its four companion *Usages* are formalized in `Papers/pascal_triangle_arithmetique_1654/Main.lean` under `namespace Papers.pascal_triangle_arithmetique_1654`:

1. **Construction and Nineteen Consequences** (*Traité du triangle arithmétique*, pp. 446–464):
   - Arbitrary-generator cell recurrence `pascalCell`, base exponent `baseExponent` (`baseExponent_relation`), base indexing `baseCell`, prefix/full base sums `basePrefixSum`/`baseSum`, rank sums `parallelRankSum`/`perpRankSum`, *Dividente* diagonal `dividenteCell`, and generator scaling `pascalCell_scale`.
   - *Conséquences 1–19*: `consequence_1_parallel`, `consequence_1_perp`, `consequence_2`, `consequence_3`, `consequence_4`, `consequence_4_sub`, `consequence_5`, `consequence_6`, `consequence_7`, `consequence_8`, `consequence_9`, `consequence_9_sub`, `consequence_10`, `consequence_11_parallel`, `consequence_11_perp`, `consequence_12`, `consequence_12_rat`, `consequence_13`, `consequence_14`, `consequence_15`, `consequence_16`, `consequence_17`, `consequence_18`, `consequence_19`.
   - Closed-form *Problème*: `problem_closed_form_mul`, `problem_closed_form`, and binomial-coefficient identification `pascalCell_eq_choose`.
2. **Numerical Orders** (*Usage du Triangle Arithmétique pour les Ordres Numériques*, pp. 465–469):
   - `numericOrder`, identification `numericOrder_eq_pascalCell`, and explicit formulas `numericOrder_one`–`numericOrder_four`.
3. **Combinations** (*Usage du Triangle Arithmétique pour les Combinaisons*, pp. 469–477):
   - Canonical unordered combinations without repetition `combCount` (`Finset.powersetCard`), `combCount_eq_choose`, *Lemmes 1–4* (`comb_lemma_1`–`comb_lemma_4`), `comb_total_sum`, and *Propositions 1–3* (`comb_prop_1`–`comb_prop_3`).
4. **Problem of Points** (*Usage du Triangle Arithmétique pour déterminer les Partys*, pp. 478–498):
   - Single-game fair share `fairSingleGame`, *Principes 1–2* (`party_principle_1`, `party_principle_2`), *Corollaire 2* (`party_corollary_2`), and `party_fraction_lemma`.
   - Recursive multi-game share `partyShare`, zero-sum symmetry `partyShare_add_symm`, *Cas 1–7* (`party_case_1`–`party_case_7`), and *Problèmes / Propositions 1–4* (`party_prop_1`, `party_prop_1_ratio`, `party_prop_2`, `party_prop_3`, `party_prop_3_cor`, `party_prop_4`, `party_prop_4_formula`).
5. **Powers of Binomials and Apotomes** (*Usage pour trouver les puissances des binômes et des apotômes*, pp. 499–503):
   - `binomial_pow`, `binomial_unit_pow`, and `apotome_pow`.
6. **Historical Numerical Examples**: `pascal_examples_witness` checks Pascal's concrete values across every section of the treatise.

## Formalization Notes

- **1-indexed coordinates with zero boundary padding**: Parallel rank `p` and perpendicular rank `q` are 1-indexed as in Pascal's text, with index `0` padded by `0` in `pascalCell` and `numericOrder` to capture Pascal's remark that cells in the first parallel or perpendicular rank have no orthogonal predecessor.
- **Natural-number proportions**: Multiplicative cross-multiplied equalities are used over `ℕ` (matching Pascal's geometric/arithmetic ratios without truncation), paired with the guarded rational form `consequence_12_rat` (requiring `0 < g`, `1 ≤ p`, `1 ≤ q`) and exact integer division in `problem_closed_form`.
Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
