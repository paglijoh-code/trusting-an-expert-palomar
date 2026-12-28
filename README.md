# Trusting an expert about a question

This is a Lean 4 proof of the results of the paper *Trusting an Expert about a Question*. You are uncertain
about the world, and there is an expert whose opinions you do not know. *Total Trust* says that, given that
the expert's estimate of a quantity is at least `t`, your own estimate of it is at least `t`. *Value* says
that in every decision problem you expect following the expert's recommendation to be at least as good as
taking any one of the options.

K. Dorst, B. A. Levinstein, B. Salow, B. E. Husic and B. Fitelson (2021) proved that the two are equivalent.
They conjectured that they are still equivalent when both are restricted to what turns on a given question.
The direction from Value to trust is easy. The other direction is false for a question with three answers,
and that is proved here. The project also proves that no test by choices among a bounded number of options
repairs this, gives conditions that do suffice, and shows where the conjecture is right.

## What is proved

`Challenge.lean` states twenty-three theorems. `Solution.lean` proves them. All names are in the namespace
`TrustingExpert`. A question is a map `q` from worlds to answers, and its cells are the sets of worlds with
the same answer. *Marginal Value* is Value for strategies that depend only on the expert's opinion about the
question. Numbers are those of the paper (hexagon:2612.09753).

### The ten numbered results

| In the paper | Declaration | Statement |
| --- | --- | --- |
| Proposition 1 (`binary`) | `proposition_binary`, `proposition_binary_converse` | Value about a question implies marginal Value, which implies the same for two options, which implies trust. Trust suffices for two options if ties are broken one way throughout. |
| Theorem 2 (`counter`) | `theorem_counter`, `theorem_counter_distinct` | The counterexample with its numbers: four worlds, three cells. Trust holds, and every recommended strategy for at most two options is safe, however it breaks ties. Marginal Value and Value fail for three options: following is worth `-18` and waiting `0`. With `-1` for waiting the three expected values are distinct at every world, and the loss is `17`. |
| Theorem 3 (`line`) | `theorem_line`, `theorem_line_two_cells` | Trust and marginal Value are equivalent if the expert's opinions are on a line, in particular for at most two cells. |
| Lemma 4 (`meas`) | `lemma_meas` | Trust suffices if the payoff of following is about the question and the strategy is marginal. |
| Theorem 5 (`joint`) | `theorem_joint`, `theorem_joint_singletons`, `theorem_global` | Trust about the question and the expert's opinion together implies marginal Value, which implies trust. For the partition into singletons these are Total Trust and Value, and the two are equivalent. |
| Corollary 6 (`minimal`) | `corollary_min` | A counterexample, also one with unique recommendations, has at least four worlds and three cells. |
| Theorem 7 (`flow`) | `theorem_flow` | The necessary and sufficient condition of Morris and Shin. |
| Theorem 8 (`next`) | `theorem_next` | For every `k ≥ 1` an expert passes every problem with at most `k` options, for every recommended strategy that respects beliefs, and fails one with `k + 1` with a unique recommendation. For `k ≥ 2` the expert has `2k` opinions. |
| Theorem 9 (`half`) | `theorem_half` | For every `k ≥ 0` and `ε > 0` an expert passes in the same way at `k` and loses at least `1/2 - ε` with a menu of more than `k` options, payoffs in `[0, 1]` and a unique recommendation. |
| Theorem 10 (`upper`) | `theorem_upper` | For three cells, if marginal Value holds for two options, every recommended strategy loses at most `1/z` for `z ≥ 1`, `z log z ≤ 1/2`, and so less than `0.7035`, however it breaks ties. |

Theorems 8 and 9 are proved for any number `N ≥ 3` of cells.

### Claims of the text

| In the paper | Declaration | Statement |
| --- | --- | --- |
| Section 2 | `counter_positive` | The counterexample with an expert who gives every world positive probability. |
| Section 3 | `example_tie`, `example_tie_two` | The two examples about ties, with payoffs `-1/8` and `-1/2` against `0`. |
| Section 4 | `enough_options` | For an expert with `n` opinions, passing every problem with at most `n + 1` options is enough. |
| Section 4 | `trust_not_two` | Trust does not imply marginal Value for two options. |
| Section 7 | `upper_of_trust` | In Theorem 10 trust is enough. |
| Section 7 | `lambertW_eq`, `worst_loss_bounds` | The greatest loss `L_k` satisfies `1/2 ≤ L_k ≤ 2 W(1/2) < 0.7035` for every `k ≥ 2`. |

### Only in draft 6

These thirteen results are in the earlier version of the paper and not in the preprint. They are proved in the
library, in `TrustingExpert/Draft6.lean`. `Challenge.lean` does not state them, so the comparator does not
check these statements. Lean checks their proofs in the ordinary build. Numbers are those of draft 6.

| In draft 6 | Declaration | Statement |
| --- | --- | --- |
| Section 2 | `value_chain` | Marginal Value implies *strict Value*, which is Value where the expert has a single best option at every world. |
| Remark in Section 6 | `strict_value_trust` | Strict Value implies trust. |
| Section 3 | `introspective_variant` | The counterexample with an expert who is certain of their own credences. |
| Proposition 4 | `proposition_hinge` | The best-option function of the counterexample is not a pointwise limit of sums of hinges and affine functions. |
| Section 4, Proposition 5 | `proper_iff_slopes`, `proposition_acc` | Proper measures of accuracy are given by convex functions with slopes. Marginal Value holds if and only if the expert's opinion is expected to be at least as accurate as yours by every proper measure. |
| Theorem 7 and Appendix | `theorem_half_cells` | For `N` cells the upper bound is `(N - 1) W(1/(N - 1))`. |
| Section 5 | `calibrated_value`, `calibrated_sources` | Nothing is lost by following an expert to whom you are calibrated. Between two calibrated sources, passing every problem with `k` options leaves a loss of at most `8/√k`. |
| Example 10 | `example_left` | Marginal Value does not imply trust about the question and the opinion together. |
| Section 6 | `certain_expert` | If the expert is certain of their own opinion about the question, trust about the finer question is calibration. |
| Section 7 | `flow_process` | The condition of Morris and Shin read as a process. |
| Example 16 | `example_tie_payoff` | Another example about ties. |

**What is not proved.**

- The variant with positive probabilities for every small enough weight `α`. Only `α = 1/100` is formalized.
- The remark on the interval `[0.49, 0.51]` after the first example about ties, and the description of the
  counterexample by regions of the triangle.
- The remark that the exact two-action condition of Zhao et al. implies calibration, and the comparisons with
  the work of Torgersen, Stein, Bertschinger and Rauh, Johansen, Kleinberg et al., Rivkin et al. and Zhao et
  al. The paper cites these. No proof here uses them.
- From draft 6: the remark that every convex function of one quantity, or on a segment, is a limit of sums of
  hinges and affine functions; the order `k²/ε²` of the number of options in the lower bound; Theorem 3.2 of
  Dorst et al.; and the numerical checks on random frames.
- The open question of the paper: the exact value of `L_k`.

## The source

Johnny Paglino, *Trusting an Expert about a Question*, preprint, December 2026,
[hexagon:2612.09753](https://hexagonmath.org/abs/2612.09753). **It has not been peer reviewed.** The earlier version is
[draft 6](https://johnnypaglino.com/papers/trusting-an-expert-draft-6.pdf), 25 November 2026, which has other
numbers. The paper says which parts of the literature its search did not cover.

What is due to others:

- The setting, Total Trust, Value, their versions for a question, the conjecture, and the equivalence in
  Theorem 5 (`theorem_global`) are due to K. Dorst, B. A. Levinstein, B. Salow, B. E. Husic and B. Fitelson,
  *Deference Done Better*, Philosophical Perspectives 35 (2021), 99–150,
  [doi:10.1111/phpe.12156](https://doi.org/10.1111/phpe.12156). The proof here that Total Trust implies Value
  is different from theirs.
- Theorem 7 is Theorem 3.1 of S. Morris and H. S. Shin, *The Rationality and Efficacy of Decisions under
  Uncertainty and the Value of an Experiment*, Economic Theory 9 (1997), 309–324.
- The case of two cells in Theorem 3 is, apart from ties, Theorem 8 of B. Kleinberg, R. Paes Leme, J.
  Schneider and Y. Teng, *U-Calibration: Forecasting for an Unknown Agent* (2023, arXiv:2307.00168).
- For the comparison of two experiments, the gap between two actions and many is classical: see N.
  Bertschinger and J. Rauh, *The Blackwell Relation Defines No Lattice* (2014, arXiv:1401.3146), and E. N.
  Torgersen, *Comparison of Experiments when the Parameter Space is Finite* (1970). The construction for
  Theorem 8 uses the rigidity of adjacent affine pieces that is familiar from S. Johansen, *The Extremal
  Convex Functions*, Mathematica Scandinavica 34 (1974), 61–68.
- The proof of Farkas's lemma for forms on a space of any dimension follows D. Bartl (2007).

## Files

| File in `TrustingExpert/` | Content | In the paper |
| --- | --- | --- |
| `Defs.lean` | The definitions | Section 1 |
| `Local.lean` | What suffices, opinions on a line, Total Trust implies Value | Theorems 3 and 5, Lemma 4 |
| `Converse.lean`, `TwoOptions.lean` | Value implies trust, two options | Proposition 1 |
| `QRelative.lean`, `Counterexample.lean`, `Variants.lean` | The counterexample and its variants, trust without Value for two options, the second example about ties | Theorem 2, Sections 3 and 4 |
| `Ties.lean`, `Minimal.lean` | The first example about ties, the size of a counterexample | Section 3, Corollary 6 |
| `Marginal.lean`, `Joint.lean`, `Data.lean` | Opinions as points, the joint distribution of answer and opinion, frames from data | Section 4 |
| `Farkas.lean`, `Flow.lean` | The theorem of Morris and Shin | Theorem 7 |
| `TowerPoints.lean`, `Tower.lean`, `TowerCells.lean` | From `k` options to `k + 1` | Theorem 8 |
| `HalfLoss.lean`, `Bounded.lean`, `Cells.lean`, `Loss.lean` | The bounds on the loss, more cells | Theorems 9 and 10 |
| `Hinge.lean`, `Accuracy.lean`, `Net.lean` | Hinges, proper measures of accuracy, calibrated sources | Only in draft 6 |
| `Draft6.lean` | The thirteen theorems that are only in draft 6 | Only in draft 6 |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)). The
paper and this project were made with AI tools, in a project directed by the author. Claude (Anthropic)
found the counterexample, the sufficient condition, Theorem 8 and Theorem 9, wrote the proofs and the Lean
files, and wrote the text of draft 6. The text of the preprint was also written mainly by AI tools. Gemini
(Google) found and proved the upper bound (Theorem 10), and refereed drafts of the paper. **There has been
no peer review, and no independent review of this formalization by a person.**

The proofs contain no `sorry` and no `native_decide`. They use only Lean's three standard axioms: `propext`,
`Classical.choice` and `Quot.sound`. The twenty-three `sorry`s in `Challenge.lean` are deliberate: that file
only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and the
scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go through
<https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
