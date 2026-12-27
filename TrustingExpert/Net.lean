/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Bounded
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Calibrated sources: the rate

With three answers, `k` points can be chosen so that every opinion is within `8 / √k` of one of them, in
the sum of the absolute differences of coordinates. So of two calibrated sources of which the first is at
least as good in every problem with at most `k` options, the first is worse by at most `8 / √k` in any
problem with payoffs in `[0, 1]`.
-/

open Finset

namespace TrustingExpert

/-- A number in `[0, 1]` is within `1 / m` of one of `0, 1/m, …, (m-1)/m`. -/
theorem exists_grid {m : ℕ} (hm : 0 < m) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∃ i : Fin m, |a - (i : ℕ) / m| ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hf := Nat.floor_le (mul_nonneg h0 hm'.le)
  have hf' := Nat.lt_floor_add_one (a * m)
  rcases lt_or_ge ⌊a * m⌋₊ m with h | h
  · refine ⟨⟨_, h⟩, ?_⟩
    have e : a - (⌊a * m⌋₊ : ℝ) / m = (a * m - ⌊a * m⌋₊) / m := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hm'.le)]
    exact div_le_div_of_nonneg_right (by linarith) hm'.le
  · refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have h2 : (m : ℝ) ≤ a * m := le_trans (by exact_mod_cast h) hf
    have h3 : a = 1 := le_antisymm h1 (by nlinarith)
    have e : a - ((m - 1 : ℕ) : ℝ) / m = 1 / m := by
      rw [Nat.cast_sub (by omega), h3]
      field_simp
      push_cast
      ring
    simp only [e]
    rw [abs_of_nonneg (by positivity)]

/-- **A net of `k` points.** -/
theorem exists_net {k : ℕ} (hk : 0 < k) :
    ∃ net : Fin k → Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, (∀ u, 0 ≤ x u) → ∑ u, x u = 1 →
      ∃ l, ∑ u, |x u - net l u| ≤ 8 / √k := by
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt k := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ Nat.sqrt_pos.2 hk
  have hmk : m * m ≤ k := hm ▸ Nat.sqrt_le k
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : √(k : ℝ) ≤ 2 * m := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : k < (m + 1) * (m + 1) := hm ▸ Nat.lt_succ_sqrt k
    have h2 : (k : ℝ) ≤ (m + 1) * (m + 1) := by exact_mod_cast h1.le
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith
  have hbd : 4 / (m : ℝ) ≤ 8 / √k := by
    rw [div_le_div_iff₀ hm' (Real.sqrt_pos.2 hk')]
    linarith
  let g : Fin m × Fin m → Fin 3 → ℝ := fun p =>
    ![(p.1 : ℕ) / m, (p.2 : ℕ) / m, 1 - (p.1 : ℕ) / m - (p.2 : ℕ) / m]
  refine ⟨fun l => if h : (l : ℕ) < m * m then g (finProdFinEquiv.symm ⟨l, h⟩) else 0,
    fun x hx hx1 => ?_⟩
  rw [Fin.sum_univ_three] at hx1
  obtain ⟨i, hi⟩ := exists_grid hm0 (hx 0) (by linarith [hx 1, hx 2])
  obtain ⟨j, hj⟩ := exists_grid hm0 (hx 1) (by linarith [hx 0, hx 2])
  have hl := (finProdFinEquiv (i, j)).2
  refine ⟨⟨finProdFinEquiv (i, j), lt_of_lt_of_le hl hmk⟩, le_trans ?_ hbd⟩
  simp only [hl, dite_true, Fin.eta, Equiv.symm_apply_apply, g, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e : x 2 - (1 - ((i : ℕ) : ℝ) / m - ((j : ℕ) : ℝ) / m) =
      -((x 0 - ((i : ℕ) : ℝ) / m) + (x 1 - ((j : ℕ) : ℝ) / m)) := by linarith
  have h1 := abs_add_le (x 0 - ((i : ℕ) : ℝ) / m) (x 1 - ((j : ℕ) : ℝ) / m)
  rw [e, abs_neg]
  have h2 : 4 / (m : ℝ) = 1 / m + 1 / m + (1 / m + 1 / m) := by ring
  linarith

/-- **Calibrated sources, with a rate.** The opinions of two calibrated sources about a question with
three answers have weights `μ` and `ν`. If the first is at least as good to act on as the second in every
problem with at most `k` options, it is worse by at most `8 / √k` in every problem with payoffs in
`[0, 1]`. -/
theorem calibrated_loss_le_rate {I J : Type*} [Fintype I] [Fintype J] {μ : I → ℝ} {ν : J → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    {x : I → Fin 3 → ℝ} {y : J → Fin 3 → ℝ} (hy : ∀ i u, 0 ≤ y i u) (hy1 : ∀ i, ∑ u, y i u = 1)
    {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ o : Fin k → Fin 3 → ℝ, ∀ (S : I → Fin k) (T : J → Fin k),
      (∀ i l, payoff (o l) (x i) ≤ payoff (o (S i)) (x i)) →
      (∀ i l, payoff (o l) (y i) ≤ payoff (o (T i)) (y i)) →
      ∑ i, ν i * payoff (o (T i)) (y i) ≤ ∑ i, μ i * payoff (o (S i)) (x i))
    {n : ℕ} {o : Fin n → Fin 3 → ℝ} (ho0 : ∀ l u, 0 ≤ o l u) (ho1 : ∀ l u, o l u ≤ 1)
    {S : I → Fin n} (hS : ∀ i l, payoff (o l) (x i) ≤ payoff (o (S i)) (x i))
    {T : J → Fin n} :
    ∑ i, ν i * payoff (o (T i)) (y i) - 8 / √k ≤ ∑ i, μ i * payoff (o (S i)) (x i) := by
  obtain ⟨net, hnet⟩ := exists_net hk0
  choose near hnear using fun i => hnet (y i) (hy i) (hy1 i)
  exact calibrated_loss_le hμ hν hν1 hk net near hnear ho0 ho1 hS

end TrustingExpert
