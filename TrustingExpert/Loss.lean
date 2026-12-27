/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Cells
public import TrustingExpert.HalfLoss
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The greatest loss

`worstLoss N k` is the least upper bound of what can be lost by following an expert who passes every
problem with at most `k` options about a question with `N` cells, in problems with payoffs between `0`
and `1`. For `N = 3` it is at least `1/2` and at most `2 W(1/2)`, where `W` is Lambert's function.
-/

open Finset
open Real (exp log exp_lt_exp exp_pos one_le_exp log_exp log_lt_log log_nonneg log_le_iff_le_exp
  sum_le_exp_of_nonneg)

namespace TrustingExpert

/-! ### Lambert's function -/

/-- Lambert's function `W` for arguments `y ≥ 0`: the `w ≥ 0` with `w e^w = y`. -/
noncomputable def lambertW (y : ℝ) : ℝ := sSup {w | 0 ≤ w ∧ w * exp w ≤ y}

theorem mul_exp_lt {v w : ℝ} (hv : 0 ≤ v) (h : v < w) : v * exp v < w * exp w :=
  mul_lt_mul'' h (exp_lt_exp.2 h) hv (exp_pos v).le

theorem lambertW_unique {y w : ℝ} (hw : 0 ≤ w) (h : w * exp w = y) : lambertW y = w := by
  refine IsGreatest.csSup_eq ⟨⟨hw, h.le⟩, fun v hv => ?_⟩
  by_contra hcon
  have := mul_exp_lt hw (not_le.1 hcon)
  linarith [hv.2]

theorem lambertW_spec {y : ℝ} (hy : 0 ≤ y) : 0 ≤ lambertW y ∧ lambertW y * exp (lambertW y) = y := by
  have hc : ContinuousOn (fun w : ℝ => w * exp w) (Set.Icc 0 y) := by fun_prop
  have h1 : y ∈ Set.Icc ((0 : ℝ) * exp 0) (y * exp y) :=
    ⟨by simpa using hy, le_mul_of_one_le_right hy (one_le_exp hy)⟩
  obtain ⟨w, hw, h2⟩ := intermediate_value_Icc hy hc h1
  rw [lambertW_unique hw.1 h2]
  exact ⟨hw.1, h2⟩

/-- The best number `z` in the upper bound: `c z log z = 1` at `z = exp (W(1/c))`, where
`1 / z = c W(1/c)`. -/
theorem lambertW_solves {c : ℝ} (hc : 0 < c) :
    1 ≤ exp (lambertW (1 / c)) ∧
    c * (exp (lambertW (1 / c)) * log (exp (lambertW (1 / c)))) = 1 ∧
    1 / exp (lambertW (1 / c)) = c * lambertW (1 / c) := by
  obtain ⟨h0, h1⟩ := lambertW_spec (y := 1 / c) (by positivity)
  set w := lambertW (1 / c)
  have h2 : c * (w * exp w) = 1 := by rw [h1, mul_one_div_cancel hc.ne']
  refine ⟨one_le_exp h0, ?_, ?_⟩
  · rw [log_exp]; linarith
  · rw [div_eq_iff (exp_pos w).ne']; linarith

/-- It is the best: no other admissible `z` gives a smaller bound. -/
theorem le_one_div_of_mul_log_le {c z : ℝ} (hc : 0 < c) (hz : 1 ≤ z) (h : c * (z * log z) ≤ 1) :
    c * lambertW (1 / c) ≤ 1 / z := by
  obtain ⟨h1, h2, h3⟩ := lambertW_solves hc
  rw [← h3]
  refine one_div_le_one_div_of_le (by linarith) ?_
  by_contra hcon
  rw [not_le] at hcon
  have h4 := log_lt_log (exp_pos _) hcon
  have h5 := mul_lt_mul'' hcon h4 (exp_pos _).le (log_nonneg h1)
  have h6 := mul_lt_mul_of_pos_left h5 hc
  linarith

theorem two_mul_lambertW_lt : 2 * lambertW (1 / 2) < 0.7035 := by
  have hlog : log (100000 / 70349) ≤ 70349 / 200000 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := le_one_div_of_mul_log_le (c := 2) (z := 100000 / 70349) two_pos (by norm_num)
    (by linarith)
  refine h.trans_lt ?_
  norm_num

/-! ### The greatest loss -/

/-- The losses: your expectation of an option less that of following, over all finite frames with a
question with `N` cells in which every problem with at most `k` options is passed, all problems about
the question with payoffs in `[0, 1]`, all recommended strategies that depend only on the marginal,
and all options. -/
def losses (N k : ℕ) : Set ℝ :=
  {x | ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin N) (π : Credence Ω) (P : Frame Ω),
    Function.Surjective q ∧ ValueQK k q π P ∧
    ∃ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n) (j : Fin n),
      (∀ i, QMeasurable q (O i)) ∧ (∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) ∧
      DependsOnMarginal q P S ∧ Recommended P O S ∧
      x = expect π (O j) - expect π (follow O S)}

/-- The least upper bound of the losses. -/
noncomputable def worstLoss (N k : ℕ) : ℝ := sSup (losses N k)

/-- **The upper bound**, for a question with `N` cells. -/
theorem losses_le {N k : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ losses N k) :
    x ≤ (N - 1) * lambertW (1 / (N - 1)) := by
  obtain ⟨Ω, _, q, π, P, hq, hV, n, O, S, j, hO, hb, -, hR, rfl⟩ := hx
  have hc : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨h1, h2, h3⟩ := lambertW_solves hc
  choose o ho using fun i => (hO i).exists_eq
  obtain rfl : O = fun i w => o i (q w) := funext ho
  have hb' : ∀ i t, 0 ≤ o i t ∧ o i t ≤ 1 := fun i t => by
    obtain ⟨w, rfl⟩ := hq t
    exact hb i w
  rw [← h3]
  exact loss_le_of_valueQK_two (hV.mono hk) h1 (by rw [Fintype.card_fin]; exact h2.le)
    (fun i t => (hb' i t).1) (fun i t => (hb' i t).2) hR j

/-- **The lower bound**, for a question with three or more cells: a loss within `ε` of `1/2`, in a
problem in which the expert has only one best option at every world. -/
theorem exists_half_loss_cells {N : ℕ} (hN : 3 ≤ N) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin N) (π : Credence Ω) (P : Frame Ω),
      Function.Surjective q ∧ ValueQKBeliefs k q π P ∧
      ∃ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n) (j : Fin n), k < n ∧
        (∀ i, QMeasurable q (O i)) ∧ (∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) ∧
        StrictlyRecommended P O S ∧
        1 / 2 - ε ≤ expect π (O j) - expect π (follow O S) := by
  obtain ⟨m, π, P, hV, n, o, S, j, hkn, hb, hS, hl⟩ := exists_half_loss k hε
  obtain ⟨w₀⟩ : Nonempty (Fin 3 × HalfLoss.Op m) := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    have h1 := π.sum_one
    simp at h1
  have he : Function.Injective (Fin.castLE hN) := Fin.castLE_injective hN
  refine ⟨_, inferInstance, Cells.quest (Fin.castLE hN) Prod.fst, Cells.cred (Fin N) π,
    Cells.frame (Fin N) P w₀, Cells.quest_surjective _ _, Cells.valueQKBeliefs hV w₀, n,
    fun i p => Cells.opt (Fin.castLE hN) (o i) (Cells.quest (Fin.castLE hN) Prod.fst p),
    fun p => S (Cells.back (Fin N) w₀ p), j, hkn, fun i => qMeasurable_comp _ _,
    fun i p => Cells.opt_mem he (hb i) _, Cells.strictlyRecommended he hS w₀, ?_⟩
  rw [Cells.expect_opt he, Cells.expect_follow he Prod.fst π o S w₀]
  exact hl

theorem exists_mem_losses {N : ℕ} (hN : 3 ≤ N) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ losses N k, 1 / 2 - ε ≤ x := by
  obtain ⟨Ω, _, q, π, P, hq, hV, n, O, S, j, -, hO, hb, hS, hl⟩ := exists_half_loss_cells hN k hε
  refine ⟨_, ⟨Ω, _, q, π, P, hq, hV.valueQK, n, O, S, j, hO, hb, hS.dependsOnMarginal hO, ?_, rfl⟩, hl⟩
  intro w l
  by_cases h : l = S w
  · rw [h]
  · exact (hS w l h).le

/-- The greatest loss is a least upper bound in the proper sense: the losses are bounded and there are
some. -/
theorem isLUB_worstLoss {N k : ℕ} (hN : 3 ≤ N) (hk : 2 ≤ k) :
    IsLUB (losses N k) (worstLoss N k) := by
  obtain ⟨x, hx, -⟩ := exists_mem_losses hN k one_pos
  exact isLUB_csSup ⟨x, hx⟩ ⟨_, fun y hy => losses_le (by omega) hk hy⟩

/-- With `N ≥ 3` cells the greatest loss is at least `1/2` and at most `1 / z`, where
`(N - 1) z log z = 1`. -/
theorem worstLoss_bounds {N k : ℕ} (hN : 3 ≤ N) (hk : 2 ≤ k) :
    1 / 2 ≤ worstLoss N k ∧ worstLoss N k ≤ (N - 1) * lambertW (1 / (N - 1)) := by
  have h := isLUB_worstLoss hN hk
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, h.2 fun y hy => losses_le (by omega) hk hy⟩
  obtain ⟨x, hx, hl⟩ := exists_mem_losses hN k hε
  linarith [h.1 hx]

/-- **No bounded number of options comes close.** With three cells and any `k ≥ 2` the greatest loss is
at least `1/2` and at most `2 W(1/2) < 0.7035`. -/
theorem worstLoss_three {k : ℕ} (hk : 2 ≤ k) :
    1 / 2 ≤ worstLoss 3 k ∧ worstLoss 3 k ≤ 2 * lambertW (1 / 2) ∧
      2 * lambertW (1 / 2) < 0.7035 := by
  have h := worstLoss_bounds (N := 3) le_rfl hk
  have e : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [e] at h
  exact ⟨h.1, h.2, two_mul_lambertW_lt⟩

end TrustingExpert
