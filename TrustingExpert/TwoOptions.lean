/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Marginal

@[expose] public section

/-!
# Two options, and strict Value

* `two_options`: trust about a question controls every choice between two options about it, provided
  ties are broken one way throughout.
* `totalTrustQ_of_valueQStrict`: strict Value about a question implies trust about it.
-/

open Finset Filter Topology

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- On a finite frame `[E(D) > 0]` is `[E(D) ≥ t]` for some `t > 0`. -/
theorem exists_pos_threshold (P : Frame Ω) (D : Ω → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ w, 0 < expect (P w) D ↔ t ≤ expect (P w) D := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w, 0 < expect (P w) D → t < expect (P w) D := by
    rw [eventually_all]
    intro w
    by_cases hw : 0 < expect (P w) D
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hw)] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hw
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, fun w => ⟨fun hw => (ht w hw).le, fun hw => lt_of_lt_of_le ht0 hw⟩⟩

/-- If `D` is chosen where the expert expects it to be positive, with ties all chosen or all not, then
`π` expects no loss from the choice. -/
theorem sum_nonneg_of_side {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    {D : Ω → ℝ} (hD : QMeasurable q D) {A : Finset Ω}
    (hA : (∀ w, w ∈ A ↔ 0 ≤ expect (P w) D) ∨ ∀ w, w ∈ A ↔ 0 < expect (P w) D) :
    0 ≤ ∑ w ∈ A, π.w w * D w := by
  rcases hA with hA | hA
  · simpa using tt_sum h hD 0 A fun w _ => hA w
  · obtain ⟨t, ht, ht'⟩ := exists_pos_threshold P D
    refine le_trans ?_ (tt_sum h hD t A fun w _ => (hA w).trans (ht' w))
    exact mul_nonneg ht.le (sum_nonneg fun w _ => π.nonneg w)

/-- **Two options.** Suppose Total Trust about `q`, and let there be two options about `q`. If `S` is
recommended and picks the same option at all worlds where the two are tied, then following it is
expected to do at least as well as either. -/
theorem two_options {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    {O : Fin 2 → Ω → ℝ} {S : Ω → Fin 2} (hO : ∀ i, QMeasurable q (O i))
    (hrec : Recommended P O S)
    (htie : ∀ v w, expect (P v) (O 0) = expect (P v) (O 1) →
      expect (P w) (O 0) = expect (P w) (O 1) → S v = S w) (j : Fin 2) :
    expect π (O j) ≤ expect π (follow O S) := by
  classical
  obtain ⟨i, hij, hall⟩ : ∃ i : Fin 2, i ≠ j ∧ ∀ k, k = i ∨ k = j := by
    fin_cases j
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have htie' : ∀ v w, expect (P v) (O i) = expect (P v) (O j) →
      expect (P w) (O i) = expect (P w) (O j) → S v = S w := by
    fin_cases j <;> fin_cases i
    · exact absurd rfl hij
    · exact fun v w a b => htie v w a.symm b.symm
    · exact htie
    · exact absurd rfl hij
  have hD : QMeasurable q fun w => O i w - O j w := fun v w e => by
    simp only [hO i v w e, hO j v w e]
  have hEr : ∀ w, S w = i → expect (P w) (O j) ≤ expect (P w) (O i) := fun w e => e ▸ hrec w j
  have hEl : ∀ w, S w ≠ i → expect (P w) (O i) ≤ expect (P w) (O j) := fun w e => by
    have := hrec w i
    rwa [(hall (S w)).resolve_left e] at this
  have key := sum_nonneg_of_side h hD (A := univ.filter fun w => S w = i) (by
    simp only [mem_filter, mem_univ, true_and, expect_sub, sub_nonneg, sub_pos]
    by_cases ht : ∃ v, expect (P v) (O i) = expect (P v) (O j) ∧ S v = i
    · obtain ⟨v, hv, hSv⟩ := ht
      refine Or.inl fun w => ⟨hEr w, fun hw => ?_⟩
      by_contra hne
      exact hne ((htie' w v (le_antisymm (hEl w hne) hw) hv).trans hSv)
    · push Not at ht
      refine Or.inr fun w => ⟨fun hw => lt_of_le_of_ne (hEr w hw) fun e => ht w e.symm hw,
        fun hw => ?_⟩
      by_contra hne
      exact absurd (hEl w hne) (not_le.2 hw))
  have e : expect π (follow O S) - expect π (O j) =
      ∑ w ∈ univ.filter (fun w => S w = i), π.w w * (O i w - O j w) := by
    rw [← expect_sub, expect, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : S w = i
    · simp [follow, hw]
    · simp [follow, hij.symm, (hall (S w)).resolve_left hw]
  linarith

/-- **Strict Value about a question implies trust about it.** -/
theorem totalTrustQ_of_valueQStrict {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQStrict q π P) : TotalTrustQ q π P := by
  classical
  intro X hX t hpos
  unfold condExpect
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rw [le_div_iff₀ hpos]
  have hev : ∀ᶠ s in 𝓝[<] t, ∀ w, expect (P w) X < t → expect (P w) X < s := by
    rw [eventually_all]
    intro w
    by_cases hw : expect (P w) X < t
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hw)] with s hs _ using hs
    · exact Eventually.of_forall fun s h => absurd h hw
  obtain ⟨s, ⟨hs, hcs⟩, hst⟩ :=
    ((hev.and (nhdsWithin_le_nhds (Ioi_mem_nhds hc))).and self_mem_nhdsWithin).exists
  have hst : s < t := hst
  have hcs : c < s := hcs
  have hconst : ∀ e : Credence Ω, expect e (fun _ => s) = s := fun e => by
    simp only [expect, ← sum_mul, e.sum_one, one_mul]
  have h1 := h 2 ![fun _ => s, X] (fun w => if t ≤ expect (P w) X then 1 else 0) (by
      intro i
      fin_cases i
      · exact fun _ _ _ => rfl
      · exact hX) (by
      intro w j hj
      by_cases hw : t ≤ expect (P w) X
      · simp only [hw, ite_true] at hj ⊢
        fin_cases j
        · simpa [hconst] using lt_of_lt_of_le hst hw
        · exact absurd rfl hj
      · simp only [hw, ite_false] at hj ⊢
        fin_cases j
        · exact absurd rfl hj
        · simpa [hconst] using hs w (not_le.1 hw)) 0
  have e : expect π (follow ![fun _ => s, X] fun w => if t ≤ expect (P w) X then 1 else 0) =
      s + ∑ w ∈ expectAtLeast P X t, π.w w * (X w - s) := by
    rw [← hconst π, ← sub_eq_iff_eq_add', ← expect_sub, hconst, expect, expectAtLeast, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : t ≤ expect (P w) X <;> simp [follow, hw]
  rw [e] at h1
  have h2 : expect π ((![fun _ => s, X] : Fin 2 → Ω → ℝ) 0) = s := hconst π
  rw [h2] at h1
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1
  have h3 : c * π.pr (expectAtLeast P X t) ≤ s * π.pr (expectAtLeast P X t) :=
    mul_le_mul_of_nonneg_right hcs.le hpos.le
  unfold Credence.pr at h3 ⊢
  linarith

end TrustingExpert
