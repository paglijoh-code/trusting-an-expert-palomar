/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Local
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Value on problems with few options: upper bounds on the loss

* `ValueQK k`: Value w.r.t. `Q` (`ValueQMarginal`) asked only of problems with at most `k`
  options, the rival included.
* `loss_le_of_valueQK_two`: if two-option problems never lose, then for `N` cells no problem with
  payoffs in `[0, 1]` loses more than `1 / z`, where `(N - 1) z log z = 1`. For three cells this is
  `2 W(1/2) ≈ 0.7035`.
* `calibrated_loss_le`: for two calibrated sources, passing the comparison with at most `k` options
  bounds the loss in every problem by the radius of a net of `k` points.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]

namespace Bounded

theorem expect_mono (c : Credence Ω) {X Y : Ω → ℝ} (h : ∀ w, X w ≤ Y w) :
    expect c X ≤ expect c Y :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (c.nonneg w)

omit [Fintype κ] [DecidableEq κ] in
/-- A two-option problem, the rival being `0`. -/
theorem two_option {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (hV : ValueQK 2 q π P)
    (d : κ → ℝ) :
    0 ≤ ∑ w, if 0 ≤ expect (P w) (fun v => d (q v)) then π.w w * d (q w) else 0 := by
  classical
  let O : Fin 2 → Ω → ℝ := ![fun _ => 0, fun v => d (q v)]
  let S : Ω → Fin 2 := fun w => if 0 ≤ expect (P w) (fun v => d (q v)) then 1 else 0
  have hm : QMeasurable q (fun v => d (q v)) := fun v w h => by simp only [h]
  have h0 : ∀ c : Credence Ω, expect c (fun _ => (0 : ℝ)) = 0 := fun c => by simp [expect]
  have key := hV 2 le_rfl O S ?_ ?_ ?_ 0
  · have e0 : expect π (O 0) = 0 := h0 π
    rw [e0] at key
    refine key.trans (le_of_eq ?_)
    change ∑ w, π.w w * O (S w) w = _
    refine sum_congr rfl fun w _ => ?_
    by_cases h : 0 ≤ expect (P w) (fun v => d (q v))
    · have hS : S w = 1 := ite_eq_left h
      rw [ite_eq_left h, hS]; rfl
    · have hS : S w = 0 := ite_eq_right h
      rw [ite_eq_right h, hS]; exact mul_zero _
  · intro i
    fin_cases i
    · exact fun _ _ _ => rfl
    · exact hm
  · intro v w h
    simp only [S, expect_eq_of_marginal hm h]
  · intro w j
    by_cases h : 0 ≤ expect (P w) (fun v => d (q v))
    · have hS : S w = 1 := ite_eq_left h
      rw [hS]
      fin_cases j
      · change expect (P w) (fun _ => (0 : ℝ)) ≤ expect (P w) (fun v => d (q v))
        rw [h0]; exact h
      · exact le_rfl
    · have hS : S w = 0 := ite_eq_right h
      rw [hS]
      fin_cases j
      · exact le_rfl
      · change expect (P w) (fun v => d (q v)) ≤ expect (P w) (fun _ => (0 : ℝ))
        rw [h0]; exact le_of_not_ge h

/-- `A_t`: what the rival leaves on the table outside the cell `t`. -/
noncomputable def slack (q : Ω → κ) (π : Credence Ω) (r : κ → ℝ) (t : κ) : ℝ :=
  ∑ w, if q w = t then 0 else π.w w * (1 - r (q w))

omit [Fintype κ] in
theorem slack_nonneg (q : Ω → κ) (π : Credence Ω) {r : κ → ℝ} (hr : ∀ u, r u ≤ 1) (t : κ) :
    0 ≤ slack q π r t := by
  refine sum_nonneg fun w _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (π.nonneg w) (by linarith [hr (q w)])

omit [Fintype κ] in
/-- The tail bound: the weight, in the cell `t`, of the worlds where the follower loses more than
`a` is at most `A_t / a`. -/
theorem tail {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hV : ∀ d : κ → ℝ, 0 ≤ ∑ w, if 0 ≤ expect (P w) (fun v => d (q v)) then π.w w * d (q w) else 0)
    {n : ℕ}
    {o : Fin n → κ → ℝ} (ho1 : ∀ i u, o i u ≤ 1) {S : Ω → Fin n}
    (hS : Recommended P (fun i w => o i (q w)) S) (j : Fin n) (t : κ) {a : ℝ} (ha : 0 < a) :
    (∑ w, if q w = t ∧ a < o j t - o (S w) t then π.w w else 0) ≤
      slack q π (o j) t * a⁻¹ := by
  classical
  let d : κ → ℝ := fun u => if u = t then -a else 1 - o j u
  have h2 := hV d
  have hE : ∀ w, a < o j t - o (S w) t → 0 ≤ expect (P w) (fun v => d (q v)) := by
    intro w hw
    have h3 : expect (P w) (fun v => o (S w) (q v) - o j (q v)) ≤
        expect (P w) (fun v => d (q v)) := by
      refine expect_mono _ fun v => ?_
      by_cases hv : q v = t
      · simp only [d, hv, ite_true]; linarith
      · simp only [d, hv, ite_false]; linarith [ho1 (S w) (q v)]
    rw [expect_sub] at h3
    have h4 := hS w j
    linarith
  have h5 : (∑ w, if 0 ≤ expect (P w) (fun v => d (q v)) then π.w w * d (q w) else 0) ≤
      slack q π (o j) t - a * ∑ w, if q w = t ∧ a < o j t - o (S w) t then π.w w else 0 := by
    unfold slack
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun w _ => ?_
    have hp := π.nonneg w
    by_cases hq : q w = t
    · by_cases hy : a < o j t - o (S w) t
      · have hc : q w = t ∧ a < o j t - o (S w) t := ⟨hq, hy⟩
        rw [ite_eq_left (hE w hy), ite_eq_left hq, ite_eq_left hc]
        have : d (q w) = -a := by simp only [d, hq, ite_true]
        rw [this]; linarith
      · have hc : ¬ (q w = t ∧ a < o j t - o (S w) t) := fun h => hy h.2
        rw [ite_eq_left hq, ite_eq_right hc]
        have hd : d (q w) = -a := by simp only [d, hq, ite_true]
        rw [hd]
        split_ifs
        · have := mul_nonneg hp ha.le
          linarith
        · simp
    · have hc : ¬ (q w = t ∧ a < o j t - o (S w) t) := fun h => hq h.1
      rw [ite_eq_right hq, ite_eq_right hc]
      have hd : d (q w) = 1 - o j (q w) := by simp only [d, hq, ite_false]
      rw [hd]
      have hnn : 0 ≤ π.w w * (1 - o j (q w)) := mul_nonneg hp (by linarith [ho1 j (q w)])
      split_ifs
      · simp
      · simpa using hnn
  rw [← div_eq_mul_inv, le_div_iff₀ ha]
  linarith

/-- Layer cake, with the bottom layer `[0, a]` counted in full. -/
theorem le_add_integral {a ρ y : ℝ} (haρ : a ≤ ρ) (hy : y ≤ ρ) :
    y ≤ a + ∫ s in a..ρ, (if s < y then (1 : ℝ) else 0) := by
  have hanti : Antitone (fun s : ℝ => if s < y then (1 : ℝ) else 0) := by
    intro s s' h
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt h h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hnn : ∀ s : ℝ, 0 ≤ (if s < y then (1 : ℝ) else 0) := fun s => by
    split_ifs <;> norm_num
  rcases le_total y a with h | h
  · have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) haρ
      (fun s _ => hnn s)
    linarith
  · have hi1 := hanti.intervalIntegrable (μ := MeasureTheory.volume) (a := a) (b := y)
    have hi2 := hanti.intervalIntegrable (μ := MeasureTheory.volume) (a := y) (b := ρ)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hy
      (fun s _ => hnn s)
    have h1 : (∫ _ in a..y, (1 : ℝ)) ≤ ∫ s in a..y, (if s < y then (1 : ℝ) else 0) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo h intervalIntegrable_const hi1 ?_
      intro s hs
      rw [ite_eq_left hs.2]
    rw [intervalIntegral.integral_const] at h1
    simp only [smul_eq_mul, mul_one] at h1
    linarith

omit [Fintype κ] in
/-- The loss inside one cell. -/
theorem cell_loss {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hV : ∀ d : κ → ℝ, 0 ≤ ∑ w, if 0 ≤ expect (P w) (fun v => d (q v)) then π.w w * d (q w) else 0)
    {n : ℕ}
    {o : Fin n → κ → ℝ} (ho0 : ∀ i u, 0 ≤ o i u) (ho1 : ∀ i u, o i u ≤ 1) {S : Ω → Fin n}
    (hS : Recommended P (fun i w => o i (q w)) S) (j : Fin n) (t : κ) {z : ℝ} (hz : 1 ≤ z) :
    (∑ w, if q w = t then π.w w * (o j t - o (S w) t) else 0) ≤
      (∑ w, if q w = t then π.w w * o j t else 0) * z⁻¹ +
        slack q π (o j) t * Real.log z := by
  classical
  have hz0 : 0 < z := by linarith
  have hA := slack_nonneg q π (ho1 j) t
  rcases (ho0 j t).eq_or_lt with h0 | hρ
  · have hl : (∑ w, if q w = t then π.w w * (o j t - o (S w) t) else 0) ≤ 0 := by
      refine sum_nonpos fun w _ => ?_
      split_ifs
      · rw [← h0]
        have := mul_nonneg (π.nonneg w) (ho0 (S w) t)
        linarith
      · exact le_rfl
    have hr : 0 ≤ (∑ w, if q w = t then π.w w * o j t else 0) * z⁻¹ := by
      refine mul_nonneg (sum_nonneg fun w _ => ?_) (inv_nonneg.2 hz0.le)
      split_ifs
      · exact mul_nonneg (π.nonneg w) (ho0 j t)
      · exact le_rfl
    have := mul_nonneg hA (Real.log_nonneg hz)
    linarith
  · set ρ := o j t with hρdef
    set a := ρ * z⁻¹ with hadef
    have ha : 0 < a := mul_pos hρ (inv_pos.2 hz0)
    have haρ : a ≤ ρ := by
      have : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
      nlinarith
    let f : Ω → ℝ → ℝ := fun w s =>
      if q w = t then π.w w * (if s < ρ - o (S w) t then (1 : ℝ) else 0) else 0
    have hint : ∀ w, IntervalIntegrable (f w) MeasureTheory.volume a ρ := by
      intro w
      by_cases hq : q w = t
      · have hanti : Antitone (fun s : ℝ => if s < ρ - o (S w) t then (1 : ℝ) else 0) := by
          intro s s' h
          dsimp only
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (lt_of_le_of_lt h h1) h2
          · exact zero_le_one
          · exact le_rfl
        have := (hanti.intervalIntegrable (μ := MeasureTheory.volume) (a := a)
          (b := ρ)).const_mul (π.w w)
        simpa only [f, hq, ite_true] using this
      · simp only [f, hq, ite_false]
        exact intervalIntegrable_const
    have hpt : ∀ w, (if q w = t then π.w w * (ρ - o (S w) t) else 0) ≤
        (if q w = t then π.w w * a else 0) + ∫ s in a..ρ, f w s := by
      intro w
      by_cases hq : q w = t
      · simp only [f, hq, ite_true]
        rw [intervalIntegral.integral_const_mul, ← mul_add]
        refine mul_le_mul_of_nonneg_left (le_add_integral haρ ?_) (π.nonneg w)
        linarith [ho0 (S w) t]
      · simp [f, hq]
    have hsum : ∀ s ∈ Set.Icc a ρ, (∑ w, f w s) ≤ slack q π (o j) t * s⁻¹ := by
      intro s hs
      refine le_trans (le_of_eq ?_) (tail hV ho1 hS j t (lt_of_lt_of_le ha hs.1))
      refine sum_congr rfl fun w _ => ?_
      by_cases hq : q w = t
      · by_cases hy : s < ρ - o (S w) t
        · rw [ite_eq_left ⟨hq, hy⟩]; simp [f, hq, hy]
        · rw [ite_eq_right (fun h => hy h.2)]; simp [f, hq, hy]
      · rw [ite_eq_right (fun h => hq h.1)]; simp [f, hq]
    have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) MeasureTheory.volume a ρ := by
      refine intervalIntegral.intervalIntegrable_inv (fun s hs => ?_) continuousOn_id
      rw [Set.uIcc_of_le haρ] at hs
      exact (lt_of_lt_of_le ha hs.1).ne'
    have hfs : IntervalIntegrable (fun s => ∑ w, f w s) MeasureTheory.volume a ρ := by
      have h := IntervalIntegrable.sum univ fun w (_ : w ∈ univ) => hint w
      convert h using 1
      funext s
      exact (Finset.sum_apply s univ f).symm
    have hI : (∫ s in a..ρ, ∑ w, f w s) ≤ ∫ s in a..ρ, slack q π (o j) t * s⁻¹ :=
      intervalIntegral.integral_mono_on haρ hfs
        (hinv.const_mul _) hsum
    rw [intervalIntegral.integral_finsetSum fun w _ => hint w,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha hρ] at hI
    have hq : ρ / a = z := by rw [hadef]; field_simp
    rw [hq] at hI
    have htot := sum_le_sum fun w (_ : w ∈ univ) => hpt w
    rw [sum_add_distrib] at htot
    have hlast : (∑ w, if q w = t then π.w w * a else 0) =
        (∑ w, if q w = t then π.w w * ρ else 0) * z⁻¹ := by
      rw [sum_mul]
      refine sum_congr rfl fun w _ => ?_
      split_ifs
      · rw [hadef]; ring
      · ring
    rw [hlast] at htot
    linarith

theorem sum_cells (q : Ω → κ) (f : Ω → ℝ) : (∑ t, ∑ w, if q w = t then f w else 0) = ∑ w, f w := by
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp

/-- The slacks of the `N` cells add up to `N - 1` times the rival's total shortfall from `1`. -/
theorem sum_slack (q : Ω → κ) (π : Credence Ω) (r : κ → ℝ) :
    ∑ t, slack q π r t =
      ((Fintype.card κ : ℝ) - 1) * ∑ w, π.w w * (1 - r (q w)) := by
  have h : ∀ t, slack q π r t = (∑ w, π.w w * (1 - r (q w))) -
      ∑ w, if q w = t then π.w w * (1 - r (q w)) else 0 := by
    intro t
    unfold slack
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  simp only [h]
  rw [sum_sub_distrib, sum_cells, sum_const, card_univ, nsmul_eq_mul]
  ring

end Bounded

open Bounded in
/-- **The loss is bounded by the instances of trust with threshold `0`.** If these hold, then with `N` cells and payoffs in `[0, 1]` no recommended strategy loses more than `1 / z`
against any fixed option, for any `z ≥ 1` with `(N - 1) z log z ≤ 1` (best at equality). The strategy may break ties as it likes. -/
theorem loss_le_of_halfspace {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hV : ∀ d : κ → ℝ, 0 ≤ ∑ w, if 0 ≤ expect (P w) (fun v => d (q v)) then π.w w * d (q w) else 0) {z : ℝ} (hz : 1 ≤ z)
    (hzl : ((Fintype.card κ : ℝ) - 1) * (z * Real.log z) ≤ 1)
    {n : ℕ} {o : Fin n → κ → ℝ} (ho0 : ∀ i u, 0 ≤ o i u) (ho1 : ∀ i u, o i u ≤ 1)
    {S : Ω → Fin n} (hS : Recommended P (fun i w => o i (q w)) S) (j : Fin n) :
    expect π (fun w => o j (q w)) - expect π (follow (fun i w => o i (q w)) S) ≤ 1 / z := by
  classical
  have hz0 : 0 < z := by linarith
  have h1 := sum_le_sum fun t (_ : t ∈ (univ : Finset κ)) => cell_loss hV ho0 ho1 hS j t hz
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_slack] at h1
  have e1 : (∑ t, ∑ w, if q w = t then π.w w * (o j t - o (S w) t) else 0) =
      expect π (fun w => o j (q w)) - expect π (follow (fun i w => o i (q w)) S) := by
    rw [← expect_sub, expect, ← sum_cells q]
    refine sum_congr rfl fun t _ => sum_congr rfl fun w _ => ?_
    by_cases h : q w = t
    · simp [h, follow]
    · simp [h]
  have e2 : (∑ t, ∑ w, if q w = t then π.w w * o j t else 0) = ∑ w, π.w w * o j (q w) := by
    rw [← sum_cells q]
    refine sum_congr rfl fun t _ => sum_congr rfl fun w _ => ?_
    by_cases h : q w = t
    · simp [h]
    · simp [h]
  have e3 : (∑ w, π.w w * (1 - o j (q w))) = 1 - ∑ w, π.w w * o j (q w) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, π.sum_one]
  rw [e1, e2, e3] at h1
  set X := ∑ w, π.w w * o j (q w)
  have hX : 0 ≤ 1 - X := by
    rw [← e3]
    exact sum_nonneg fun w _ => mul_nonneg (π.nonneg w) (by linarith [ho1 j (q w)])
  have hN : ((Fintype.card κ : ℝ) - 1) * Real.log z ≤ z⁻¹ := by
    rw [← one_div, le_div_iff₀ hz0]
    linarith
  have hl : ((Fintype.card κ : ℝ) - 1) * (1 - X) * Real.log z ≤ (1 - X) * z⁻¹ := by
    calc _ = (1 - X) * (((Fintype.card κ : ℝ) - 1) * Real.log z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN hX
  rw [one_div]
  linarith

/-- **The loss is bounded by two-option problems alone.** If no problem with at most two options
loses, then with `N` cells and payoffs in `[0, 1]` no recommended strategy loses more than `1 / z`
against any fixed option, for any `z ≥ 1` with `(N - 1) z log z ≤ 1` (best at equality). The strategy may break ties as it likes. -/
theorem loss_le_of_valueQK_two {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hV : ValueQK 2 q π P) {z : ℝ} (hz : 1 ≤ z)
    (hzl : ((Fintype.card κ : ℝ) - 1) * (z * Real.log z) ≤ 1)
    {n : ℕ} {o : Fin n → κ → ℝ} (ho0 : ∀ i u, 0 ≤ o i u) (ho1 : ∀ i u, o i u ≤ 1)
    {S : Ω → Fin n} (hS : Recommended P (fun i w => o i (q w)) S) (j : Fin n) :
    expect π (fun w => o j (q w)) - expect π (follow (fun i w => o i (q w)) S) ≤ 1 / z := by
  exact loss_le_of_halfspace (Bounded.two_option hV) hz hzl ho0 ho1 hS j

omit [Fintype κ] [DecidableEq κ] in
/-- Trust about the question at the threshold `0`. -/
theorem TotalTrustQ.halfspace {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    (d : κ → ℝ) :
    0 ≤ ∑ w, if 0 ≤ expect (P w) (fun v => d (q v)) then π.w w * d (q w) else 0 := by
  classical
  have h1 := tt_sum h (X := fun w => d (q w)) (fun v w e => by simp only [e]) 0
    (univ.filter fun w => 0 ≤ expect (P w) fun v => d (q v)) fun w _ => by simp
  rwa [zero_mul, sum_filter] at h1

/-- **Trust alone bounds the loss.** With three cells and trust about the question, no recommended
strategy, however it breaks ties, loses more than `1 / z` in a problem with payoffs in `[0, 1]`, for any
`z ≥ 1` with `z log z ≤ 1/2`. The payoffs are given as functions on the worlds. -/
theorem TotalTrustQ.loss_le_three {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω}
    (h : TotalTrustQ q π P) {n : ℕ} {O : Fin n → Ω → ℝ} {S : Ω → Fin n}
    (hO : ∀ i, QMeasurable q (O i)) (hb : ∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) (hS : Recommended P O S)
    (j : Fin n) {z : ℝ} (hz : 1 ≤ z) (hzl : z * Real.log z ≤ 1 / 2) :
    expect π (O j) - expect π (follow O S) ≤ 1 / z := by
  classical
  let o : Fin n → Fin 3 → ℝ := fun i t => if ht : ∃ w, q w = t then O i ht.choose else 0
  have ho : O = fun i w => o i (q w) := by
    funext i w
    have hw : ∃ v, q v = q w := ⟨w, rfl⟩
    simp only [o, hw, dite_true]
    exact hO i _ _ hw.choose_spec.symm
  have ho1 : ∀ i t, 0 ≤ o i t ∧ o i t ≤ 1 := fun i t => by
    simp only [o]
    split_ifs
    · exact hb _ _
    · exact ⟨le_rfl, zero_le_one⟩
  clear_value o
  subst ho
  refine loss_le_of_halfspace h.halfspace hz ?_ (fun i t => (ho1 i t).1) (fun i t => (ho1 i t).2) hS j
  rw [Fintype.card_fin]
  push_cast
  linarith

/-- The bound as a number. -/
theorem TotalTrustQ.loss_lt_three {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω}
    (h : TotalTrustQ q π P) {n : ℕ} {O : Fin n → Ω → ℝ} {S : Ω → Fin n}
    (hO : ∀ i, QMeasurable q (O i)) (hb : ∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) (hS : Recommended P O S)
    (j : Fin n) : expect π (O j) - expect π (follow O S) < 0.7035 := by
  have hlog : Real.log (100000 / 70349) ≤ 70349 / 200000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine lt_of_le_of_lt (h.loss_le_three hO hb hS j (z := 100000 / 70349) (by norm_num)
    (by linarith)) ?_
  norm_num

/-- The three-cell case, as in the paper: at `z log z = 1/2`, `1 / z = 2 W(1/2) ≈ 0.70347`. -/
theorem loss_le_three {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω}
    (hV : ValueQK 2 q π P) {z : ℝ} (hz : 1 ≤ z) (hzl : z * Real.log z ≤ 1 / 2)
    {n : ℕ} {o : Fin n → Fin 3 → ℝ} (ho0 : ∀ i u, 0 ≤ o i u) (ho1 : ∀ i u, o i u ≤ 1)
    {S : Ω → Fin n} (hS : Recommended P (fun i w => o i (q w)) S) (j : Fin n) :
    expect π (fun w => o j (q w)) - expect π (follow (fun i w => o i (q w)) S) ≤ 1 / z := by
  refine loss_le_of_valueQK_two hV hz ?_ ho0 ho1 hS j
  rw [Fintype.card_fin]
  push_cast
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem ValueQK.mono {k l : ℕ} (hkl : k ≤ l) {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hV : ValueQK l q π P) : ValueQK k q π P :=
  fun n hn => hV n (hn.trans hkl)

/-- **The upper bound as a number.** With three cells, if no problem with at most `k ≥ 2` options
loses, then no problem with payoffs in `[0, 1]` loses `0.7035`, however ties are broken. -/
theorem loss_lt_three {k : ℕ} (hk : 2 ≤ k) {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω}
    (hV : ValueQK k q π P)
    {n : ℕ} {o : Fin n → Fin 3 → ℝ} (ho0 : ∀ i u, 0 ≤ o i u) (ho1 : ∀ i u, o i u ≤ 1)
    {S : Ω → Fin n} (hS : Recommended P (fun i w => o i (q w)) S) (j : Fin n) :
    expect π (fun w => o j (q w)) - expect π (follow (fun i w => o i (q w)) S) < 0.7035 := by
  have hlog : Real.log (100000 / 70349) ≤ 70349 / 200000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := loss_le_three (hV.mono hk) (z := 100000 / 70349) (by norm_num) (by linarith)
    ho0 ho1 hS j
  refine lt_of_le_of_lt h ?_
  norm_num

/-! ### Calibrated sources -/

omit [DecidableEq κ] in
/-- **Calibrated sources.** Opinions are indexed by finite types with weights `μ`, `ν`; since the
sources are calibrated, following one earns the average of what it expects. If the first source
does at least as well as the second in every problem with at most `k` options, and every opinion of
the second is within `h` (in the sum of absolute differences) of one of `k` points, then in
every problem with payoffs in `[0, 1]` the first does worse by at most `h`. -/
theorem calibrated_loss_le {I J : Type*} [Fintype I] [Fintype J] {μ : I → ℝ} {ν : J → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1) {x : I → κ → ℝ} {y : J → κ → ℝ}
    {k : ℕ}
    (hk : ∀ o : Fin k → κ → ℝ, ∀ (S : I → Fin k) (T : J → Fin k),
      (∀ i l, payoff (o l) (x i) ≤ payoff (o (S i)) (x i)) →
      (∀ i l, payoff (o l) (y i) ≤ payoff (o (T i)) (y i)) →
      ∑ i, ν i * payoff (o (T i)) (y i) ≤ ∑ i, μ i * payoff (o (S i)) (x i))
    {h : ℝ} (net : Fin k → κ → ℝ) (near : J → Fin k)
    (hnet : ∀ i, ∑ u, |y i u - net (near i) u| ≤ h)
    {n : ℕ} {o : Fin n → κ → ℝ} (ho0 : ∀ l u, 0 ≤ o l u) (ho1 : ∀ l u, o l u ≤ 1)
    {S : I → Fin n} (hS : ∀ i l, payoff (o l) (x i) ≤ payoff (o (S i)) (x i))
    {T : J → Fin n} :
    ∑ i, ν i * payoff (o (T i)) (y i) - h ≤ ∑ i, μ i * payoff (o (S i)) (x i) := by
  classical
  -- there is at least one opinion, hence an option and a net point
  obtain ⟨i₀⟩ : Nonempty J := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    simp at hν1
  have : Nonempty (Fin n) := ⟨T i₀⟩
  have : Nonempty (Fin k) := ⟨near i₀⟩
  have hb : ∀ l : Fin k, ∃ b : Fin n, ∀ b', payoff (o b') (net l) ≤ payoff (o b) (net l) :=
    fun l => Finite.exists_max fun b => payoff (o b) (net l)
  choose b hb using hb
  have hSk : ∀ i, ∃ l : Fin k, ∀ l', payoff (o (b l')) (x i) ≤ payoff (o (b l)) (x i) :=
    fun i => Finite.exists_max fun l => payoff (o (b l)) (x i)
  have hTk : ∀ i, ∃ l : Fin k, ∀ l', payoff (o (b l')) (y i) ≤ payoff (o (b l)) (y i) :=
    fun i => Finite.exists_max fun l => payoff (o (b l)) (y i)
  choose Sk hSk using hSk
  choose Tk hTk using hTk
  have h1 := hk (fun l => o (b l)) Sk Tk hSk hTk
  have h2 : ∑ i, μ i * payoff (o (b (Sk i))) (x i) ≤ ∑ i, μ i * payoff (o (S i)) (x i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hS i _) (hμ i)
  have h3 : ∀ i, payoff (o (T i)) (y i) - h ≤ payoff (o (b (Tk i))) (y i) := by
    intro i
    have e1 := hTk i (near i)
    have e2 := hb (near i) (T i)
    have e3 : payoff (o (T i)) (y i) - payoff (o (b (near i))) (y i) -
        (payoff (o (T i)) (net (near i)) - payoff (o (b (near i))) (net (near i))) ≤ h := by
      refine le_trans ?_ (hnet i)
      unfold payoff
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun u _ => ?_
      have hd : |o (T i) u - o (b (near i)) u| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [ho0 (T i) u, ho1 (T i) u, ho0 (b (near i)) u, ho1 (b (near i)) u]
      calc _ = (o (T i) u - o (b (near i)) u) * (y i u - net (near i) u) := by ring
        _ ≤ |(o (T i) u - o (b (near i)) u) * (y i u - net (near i) u)| := le_abs_self _
        _ = |o (T i) u - o (b (near i)) u| * |y i u - net (near i) u| := abs_mul _ _
        _ ≤ 1 * |y i u - net (near i) u| :=
            mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        _ = _ := one_mul _
    linarith
  have h4 : ∑ i, ν i * payoff (o (T i)) (y i) - h ≤ ∑ i, ν i * payoff (o (b (Tk i))) (y i) := by
    have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset J)) =>
      mul_le_mul_of_nonneg_left (h3 i) (hν i)
    simp only [mul_sub, sum_sub_distrib] at h5
    rw [← sum_mul, hν1, one_mul] at h5
    exact h5
  linarith

end TrustingExpert
