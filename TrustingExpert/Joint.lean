/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.TwoOptions
public import TrustingExpert.Bounded

@[expose] public section

/-!
# Trust and value depend only on the joint distribution

`joint q π P x t` is the weight that `π` gives to worlds where the expert's marginal on the question is
`x` and the answer is `t`. Total Trust, marginal Value, strict Value and Value for at most `k` options
are restated in terms of these weights.
-/

open Finset Filter Topology

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

open Classical in
/-- The expert's opinions about the question at the worlds of positive weight. -/
noncomputable def opinions (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Finset (κ → ℝ) :=
  (univ.filter fun w => 0 < π.w w).image fun w => marg q (P w)

open Classical in
/-- The weight of the worlds where the expert's opinion is `x` and the answer is `t`. -/
noncomputable def joint (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) (t : κ) : ℝ :=
  ∑ w ∈ univ.filter (fun w => marg q (P w) = x ∧ q w = t), π.w w

theorem mem_opinions {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {x : κ → ℝ} :
    x ∈ opinions q π P ↔ ∃ w, 0 < π.w w ∧ marg q (P w) = x := by
  classical
  simp [opinions]

theorem joint_nonneg (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) (t : κ) :
    0 ≤ joint q π P x t := sum_nonneg fun w _ => π.nonneg w

variable [Fintype κ]

/-- Sums over the worlds as sums over the opinions. -/
theorem sum_joint (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (f : (κ → ℝ) → κ → ℝ) :
    ∑ w, π.w w * f (marg q (P w)) (q w) =
      ∑ x ∈ opinions q π P, payoff (f x) (joint q π P x) := by
  classical
  have e0 : ∀ x t, joint q π P x t =
      ∑ w, if marg q (P w) = x ∧ q w = t then π.w w else 0 := fun x t => by
    rw [joint, sum_filter]
    exact sum_congr rfl fun w _ => by congr
  simp only [payoff, e0, mul_sum]
  have e : ∀ x ∈ opinions q π P, (∑ t, ∑ w, f x t *
      (if marg q (P w) = x ∧ q w = t then π.w w else 0)) =
      ∑ w, if marg q (P w) = x then π.w w * f x (q w) else 0 := by
    intro x _
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases hx : marg q (P w) = x
    · simp [hx, mul_comm]
    · simp [hx]
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · have : π.w w = 0 := le_antisymm (not_lt.1 fun hw => h (mem_opinions.2 ⟨w, hw, rfl⟩))
      (π.nonneg w)
    rw [this, zero_mul]

theorem sum_joint_pos_iff {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {x : κ → ℝ} :
    0 < ∑ t, joint q π P x t ↔ x ∈ opinions q π P := by
  classical
  have e : ∑ t, joint q π P x t = ∑ w, if marg q (P w) = x then π.w w else 0 := by
    simp only [joint, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases hx : marg q (P w) = x <;> simp [hx]
  rw [e, mem_opinions]
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases hx : marg q (P w) = x
    · rw [ite_eq_left hx] at hw
      exact ⟨w, lt_of_le_of_ne (π.nonneg w) hw.symm, hx⟩
    · exact absurd (ite_eq_right hx) hw
  · rintro ⟨w, hw, hx⟩
    refine lt_of_lt_of_le ?_ (single_le_sum (fun v _ => ?_) (mem_univ w))
    · rwa [ite_eq_left hx]
    · split_ifs
      · exact π.nonneg v
      · exact le_rfl

omit [Fintype κ] in
theorem opinions_nonneg {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {x : κ → ℝ}
    (hx : x ∈ opinions q π P) (t : κ) : 0 ≤ x t := by
  obtain ⟨w, -, rfl⟩ := mem_opinions.1 hx
  exact marg_nonneg _ _ _

theorem opinions_sum {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {x : κ → ℝ}
    (hx : x ∈ opinions q π P) : ∑ t, x t = 1 := by
  obtain ⟨w, -, rfl⟩ := mem_opinions.1 hx
  exact marg_sum _ _

theorem expect_eq_sum_joint (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (o : κ → ℝ) :
    expect π (fun w => o (q w)) = ∑ x ∈ opinions q π P, payoff o (joint q π P x) :=
  sum_joint q π P fun _ => o

/-! ### Marginal Value -/

/-- Value for at most `k` options, in terms of the joint distribution. -/
theorem valueQK_iff {k : ℕ} {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQK k q π P ↔ ∀ n ≤ k, ∀ (o : Fin n → κ → ℝ) (s : (κ → ℝ) → Fin n),
      (∀ x ∈ opinions q π P, ∀ l, payoff (o l) x ≤ payoff (o (s x)) x) →
      ∀ j, ∑ x ∈ opinions q π P, payoff (o j) (joint q π P x) ≤
        ∑ x ∈ opinions q π P, payoff (o (s x)) (joint q π P x) := by
  classical
  constructor
  · intro h n hn o s hs j
    have : Nonempty (Fin n) := ⟨j⟩
    choose b hb using fun x : κ → ℝ => Finite.exists_max fun i => payoff (o i) x
    let s' : (κ → ℝ) → Fin n := fun x => if x ∈ opinions q π P then s x else b x
    have h1 := h n hn (fun i w => o i (q w)) (fun w => s' (marg q (P w)))
      (fun i => qMeasurable_comp q (o i))
      (dependsOnMarginal_iff.2 fun v w e => congrArg s' e)
      (fun w l => by
        rw [expect_comp, expect_comp]
        by_cases hw : marg q (P w) ∈ opinions q π P
        · simpa only [s', hw, ite_true] using hs _ hw l
        · simpa only [s', hw, ite_false] using hb _ l) j
    rw [expect_eq_sum_joint q π P] at h1
    refine h1.trans (le_of_eq ?_)
    refine (sum_joint q π P fun x => o (s' x)).trans (sum_congr rfl fun x hx => ?_)
    simp only [s', hx, ite_true]
  · intro h n hn O S hO hS hrec j
    choose o ho using fun i => (hO i).exists_eq
    obtain rfl : O = fun i w => o i (q w) := funext ho
    rw [dependsOnMarginal_iff] at hS
    let s : (κ → ℝ) → Fin n := fun x => if hx : ∃ w, marg q (P w) = x then S hx.choose else j
    have hs : ∀ w, S w = s (marg q (P w)) := fun w => by
      have hw : ∃ v, marg q (P v) = marg q (P w) := ⟨w, rfl⟩
      simp only [s, hw, dite_true]
      exact hS _ _ hw.choose_spec.symm
    have h1 := h n hn o s (by
      intro x hx l
      obtain ⟨w, -, rfl⟩ := mem_opinions.1 hx
      have := hrec w l
      rwa [expect_comp, expect_comp, hs w] at this) j
    rw [expect_eq_sum_joint q π P]
    refine h1.trans (le_of_eq ?_)
    rw [← sum_joint q π P fun x => o (s x)]
    exact sum_congr rfl fun w _ => by simp only [follow, hs]

omit [Fintype κ] in
theorem valueQMarginal_iff_valueQK {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∀ k, ValueQK k q π P :=
  ⟨fun h _ n _ => h n, fun h n => h n n le_rfl⟩

/-- The same with options indexed by any finite type with at most `k` elements. -/
theorem ValueQK.apply {k : ℕ} {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : ValueQK k q π P)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ k) (o : ι → κ → ℝ) (s : (κ → ℝ) → ι)
    (hs : ∀ x ∈ opinions q π P, ∀ l, payoff (o l) x ≤ payoff (o (s x)) x) (j : ι) :
    ∑ x ∈ opinions q π P, payoff (o j) (joint q π P x) ≤
      ∑ x ∈ opinions q π P, payoff (o (s x)) (joint q π P x) := by
  have e := Fintype.equivFin ι
  have := valueQK_iff.1 h _ hι (fun i => o (e.symm i)) (fun x => e (s x))
    (fun x hx l => by simpa using hs x hx (e.symm l)) (e j)
  simpa using this

/-- **Boundedly many options for boundedly many opinions.** If the expert has `n` opinions at the worlds
of positive weight, passing every problem with at most `n + 1` options is enough. -/
theorem valueQMarginal_of_card {k : ℕ} {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hk : (opinions q π P).card + 1 ≤ k) (h : ValueQK k q π P) : ValueQMarginal q π P := by
  classical
  refine valueQMarginal_iff_valueQK.2 fun m => valueQK_iff.2 fun n _ o s hs j => ?_
  let T : Finset (Fin n) := insert j ((opinions q π P).image s)
  have hT : Fintype.card T ≤ k := by
    rw [Fintype.card_coe]
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans hk)
  let s' : (κ → ℝ) → T := fun x => if hx : x ∈ opinions q π P then
    ⟨s x, mem_insert_of_mem (mem_image_of_mem s hx)⟩ else ⟨j, mem_insert_self _ _⟩
  have hs' : ∀ x ∈ opinions q π P, (s' x : Fin n) = s x := fun x hx => by simp only [s', hx, dite_true]
  have := h.apply hT (fun i => o i) s' (fun x hx l => by rw [hs' x hx]; exact hs x hx l)
    ⟨j, mem_insert_self _ _⟩
  refine this.trans (le_of_eq (sum_congr rfl fun x hx => by rw [hs' x hx]))

/-! ### Trust -/

theorem totalTrustQ_iff {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    TotalTrustQ q π P ↔ ∀ o : κ → ℝ,
      0 ≤ ∑ x ∈ (opinions q π P).filter (fun x => 0 ≤ payoff o x), payoff o (joint q π P x) := by
  classical
  have key : ∀ o : κ → ℝ,
      ∑ x ∈ (opinions q π P).filter (fun x => 0 ≤ payoff o x), payoff o (joint q π P x) =
      ∑ w ∈ expectAtLeast P (fun w => o (q w)) 0, π.w w * o (q w) := by
    intro o
    have := sum_joint q π P fun x t => if 0 ≤ payoff o x then o t else 0
    rw [sum_filter, expectAtLeast, sum_filter]
    simp only [expect_comp]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (this.symm.trans (sum_congr rfl fun w _ => ?_))
    · by_cases hx : 0 ≤ payoff o x
      · simp only [hx, ite_true]
      · simp only [hx, ite_false]; simp [payoff]
    · by_cases hx : 0 ≤ payoff o (marg q (P w)) <;> simp [hx]
  constructor
  · intro h o
    rw [key]
    simpa using tt_sum h (qMeasurable_comp q o) 0 _ fun w _ => by simp [expectAtLeast]
  · intro h X hX t hpos
    obtain ⟨o, rfl⟩ := hX.exists_eq
    have h1 := h fun u => o u - t
    rw [key] at h1
    have e : expectAtLeast P (fun w => o (q w) - t) 0 = expectAtLeast P (fun w => o (q w)) t := by
      ext w
      have : expect (P w) (fun w => o (q w) - t) = expect (P w) (fun w => o (q w)) - t := by
        rw [expect_sub]
        congr 1
        simp only [expect, ← sum_mul, (P w).sum_one, one_mul]
      simp [expectAtLeast, this]
    rw [e] at h1
    unfold condExpect
    rw [le_div_iff₀ hpos]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1
    unfold Credence.pr
    linarith

/-! ### Strict Value -/

theorem eventually_mul_lt (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < d := by
  have h : Tendsto (fun ε : ℝ => ε * c) (𝓝 0) (𝓝 (0 * c)) :=
    (continuous_id.mul continuous_const).tendsto 0
  exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hd)

theorem payoff_add_const (o x : κ → ℝ) (c : ℝ) :
    payoff (fun t => o t + c) x = payoff o x + c * ∑ t, x t := by
  simp only [payoff, add_mul, sum_add_distrib, mul_sum]

/-- Strict Value in terms of the joint distribution. Ties at worlds of zero weight can be removed by
small bonuses. -/
theorem valueQStrict_iff {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQStrict q π P ↔ ∀ (n : ℕ) (o : Fin n → κ → ℝ) (s : (κ → ℝ) → Fin n),
      (∀ x ∈ opinions q π P, ∀ l, l ≠ s x → payoff (o l) x < payoff (o (s x)) x) →
      ∀ j, ∑ x ∈ opinions q π P, payoff (o j) (joint q π P x) ≤
        ∑ x ∈ opinions q π P, payoff (o (s x)) (joint q π P x) := by
  classical
  constructor
  · intro h n o s hs j
    by_contra hcon
    rw [not_le, ← sub_pos] at hcon
    set R := opinions q π P with hR
    have : Nonempty (Fin n) := ⟨j⟩
    have E1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ R, ∀ l, l ≠ s x →
        η * ((l : ℝ) - (s x : ℝ)) < payoff (o (s x)) x - payoff (o l) x := by
      rw [eventually_all_finset]
      intro x hx
      rw [eventually_all]
      intro l
      by_cases hl : l = s x
      · exact Eventually.of_forall fun _ h => absurd hl h
      · filter_upwards [eventually_mul_lt ((l : ℝ) - (s x : ℝ)) (sub_pos.2 (hs x hx l hl))]
          with η hη _ using hη
    have E2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ w : Ω, ∀ i l : Fin n, i ≠ l →
        payoff (o i) (marg q (P w)) + η * i ≠ payoff (o l) (marg q (P w)) + η * l := by
      simp only [eventually_all]
      intro w i l hil
      have hne : (i : ℝ) ≠ l := fun e => hil (Fin.ext (by exact_mod_cast e))
      rcases lt_trichotomy (payoff (o i) (marg q (P w))) (payoff (o l) (marg q (P w)))
        with hd | hd | hd
      · filter_upwards [eventually_mul_lt ((i : ℝ) - l) (sub_pos.2 hd)] with η hη e
        linarith
      · filter_upwards [self_mem_nhdsWithin] with η hη e
        rw [hd, add_right_inj] at e
        exact hne (mul_left_cancel₀ (ne_of_gt hη) e)
      · filter_upwards [eventually_mul_lt ((l : ℝ) - i) (sub_pos.2 hd)] with η hη e
        linarith
    have E3 := eventually_mul_lt (∑ x ∈ R, ((s x : ℝ) - j) * ∑ t, joint q π P x t) hcon
    obtain ⟨η, h1, h2, h3⟩ := (E1.and (E2.and E3)).exists
    let o' : Fin n → κ → ℝ := fun i t => o i t + η * i
    choose b hb using fun x : κ → ℝ => Finite.exists_max fun i => payoff (o' i) x
    have hval : ∀ w i, payoff (o' i) (marg q (P w)) = payoff (o i) (marg q (P w)) + η * i :=
      fun w i => by rw [payoff_add_const, marg_sum, mul_one]
    have hbs : ∀ x ∈ R, b x = s x := by
      intro x hx
      by_contra hne
      have a1 := hb x (s x)
      have a2 := h1 x hx (b x) hne
      simp only [o', payoff_add_const, opinions_sum hx, mul_one] at a1
      linarith
    have a := h n (fun i w => o' i (q w)) (fun w => b (marg q (P w)))
      (fun i => qMeasurable_comp q (o' i)) (fun w l hl => by
        rw [expect_comp, expect_comp]
        refine lt_of_le_of_ne (hb _ l) ?_
        rw [hval, hval]
        exact h2 w _ _ hl) j
    rw [expect_eq_sum_joint q π P] at a
    have a' : expect π (follow (fun i w => o' i (q w)) fun w => b (marg q (P w))) =
        ∑ x ∈ R, payoff (o' (s x)) (joint q π P x) :=
      (sum_joint q π P fun x => o' (b x)).trans (sum_congr rfl fun x hx => by rw [hbs x hx])
    rw [a'] at a
    simp only [o', payoff_add_const, sum_add_distrib] at a
    simp only [sub_mul, sum_sub_distrib, mul_sub] at h3
    have e1 : ∀ f : (κ → ℝ) → ℝ, ∑ x ∈ R, η * f x * ∑ t, joint q π P x t =
        η * ∑ x ∈ R, f x * ∑ t, joint q π P x t := fun f => by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [e1 fun _ => (j : ℝ), e1 fun x => (s x : ℝ)] at a
    linarith
  · intro h n O S hO hS j
    choose o ho using fun i => (hO i).exists_eq
    obtain rfl : O = fun i w => o i (q w) := funext ho
    have hS' := hS.dependsOnMarginal hO
    rw [dependsOnMarginal_iff] at hS'
    let s : (κ → ℝ) → Fin n := fun x => if hx : ∃ w, marg q (P w) = x then S hx.choose else j
    have hs : ∀ w, S w = s (marg q (P w)) := fun w => by
      have hw : ∃ v, marg q (P v) = marg q (P w) := ⟨w, rfl⟩
      simp only [s, hw, dite_true]
      exact hS' _ _ hw.choose_spec.symm
    have h1 := h n o s (by
      intro x hx l hl
      obtain ⟨w, -, rfl⟩ := mem_opinions.1 hx
      have := hS w l (by rwa [hs w])
      rwa [expect_comp, expect_comp, hs w] at this) j
    rw [expect_eq_sum_joint q π P]
    refine h1.trans (le_of_eq ?_)
    rw [← sum_joint q π P fun x => o (s x)]
    exact sum_congr rfl fun w _ => by simp only [follow, hs]

omit [Fintype κ] in
theorem ValueQMarginal.valueQStrict {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQMarginal q π P) : ValueQStrict q π P := fun n O S hO hS =>
  h n O S hO (hS.dependsOnMarginal hO) fun w j => by
    by_cases hj : j = S w
    · rw [hj]
    · exact (hS w j hj).le

/-! ### Two frames with the same joint distribution -/

variable {Ω' : Type*} [Fintype Ω'] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
  {q' : Ω' → κ} {π' : Credence Ω'} {P' : Frame Ω'}

theorem opinions_congr (h : joint q π P = joint q' π' P') : opinions q π P = opinions q' π' P' := by
  ext x
  rw [← sum_joint_pos_iff, ← sum_joint_pos_iff, h]

/-- **Only the joint distribution matters.** Two frames in which `π` gives the same weight to every pair
of an answer and an opinion of the expert about the question agree on trust about the question and on
its versions of Value. -/
theorem congr_joint (h : joint q π P = joint q' π' P') :
    (TotalTrustQ q π P ↔ TotalTrustQ q' π' P') ∧
    (ValueQMarginal q π P ↔ ValueQMarginal q' π' P') ∧
    (ValueQStrict q π P ↔ ValueQStrict q' π' P') ∧
    ∀ k, ValueQK k q π P ↔ ValueQK k q' π' P' := by
  have hk : ∀ k, ValueQK k q π P ↔ ValueQK k q' π' P' := fun k => by
    rw [valueQK_iff, valueQK_iff, h, opinions_congr h]
  refine ⟨by rw [totalTrustQ_iff, totalTrustQ_iff, h, opinions_congr h], ?_,
    by rw [valueQStrict_iff, valueQStrict_iff, h, opinions_congr h], hk⟩
  rw [valueQMarginal_iff_valueQK, valueQMarginal_iff_valueQK]
  exact forall_congr' hk

/-- Passing every choice between two options is enough for trust about the question. -/
theorem totalTrustQ_of_valueQK_two {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQK 2 q π P) : TotalTrustQ q π P := by
  classical
  refine totalTrustQ_iff.2 fun o => ?_
  have h1 := Bounded.two_option h o
  have h2 := sum_joint q π P fun x t => if 0 ≤ payoff o x then o t else 0
  rw [sum_filter]
  refine h1.trans (le_of_eq (Eq.trans (sum_congr rfl fun w _ => ?_)
    (h2.trans (sum_congr rfl fun x _ => ?_))))
  · rw [expect_comp]
    by_cases hx : 0 ≤ payoff o (marg q (P w)) <;> simp [hx]
  · by_cases hx : 0 ≤ payoff o x
    · simp only [hx, ite_true]
    · simp only [hx, ite_false]; simp [payoff]

end TrustingExpert
