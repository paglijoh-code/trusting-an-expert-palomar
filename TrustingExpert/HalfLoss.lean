/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Data

@[expose] public section

/-!
# No bounded test of trust: half the stake can be lost

`exists_half_loss`: for every `k` and `ε > 0` there is an expert about a three-cell question that
passes every problem with at most `k` options, under every way of breaking ties, and a problem with
payoffs in `[0, 1]`, in which the expert's recommendation is everywhere unique, such that following
it loses at least `1/2 - ε` against a fixed option.

The worlds are pairs of a truth and an opinion. The opinions are `m` pairs of close twins near the
middle of one edge of the triangle, and the three vertices. A problem with few options separates few
twins, because no line passes between three pairs.
-/

open Finset

namespace TrustingExpert

namespace HalfLoss

/-! ### The opinions -/

/-- The point of the triangle at parameter `s`, moved by `d` towards the second vertex. -/
noncomputable def pt (e s d : ℝ) : Fin 3 → ℝ :=
  ![(1 - (e + s) - s ^ 2 - d) / 2, (1 - (e + s) + s ^ 2 + d) / 2, e + s]

/-- The option tangent at the parameter `s`. -/
noncomputable def tg (e s : ℝ) : Fin 3 → ℝ :=
  ![1 - 2 * s * e - s ^ 2, -1 - 2 * s * e - s ^ 2, 2 * s * (1 - e) - s ^ 2]

theorem payoff_three (o x : Fin 3 → ℝ) : payoff o x = o 0 * x 0 + o 1 * x 1 + o 2 * x 2 := by
  unfold payoff
  rw [Fin.sum_univ_three]

theorem payoff_tg (e s s' d : ℝ) : payoff (tg e s) (pt e s' d) = -(s' - s) ^ 2 - d := by
  rw [payoff_three]
  simp only [tg, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem pt_sum (e s d : ℝ) : pt e s d 0 + pt e s d 1 + pt e s d 2 = 1 := by
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Coordinates stay away from zero. -/
theorem pt_ge {e s d : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 4) (hs : 0 ≤ s) (hse : s ≤ e / 2)
    (hd : 0 ≤ d) (hd4 : d ≤ 1 / 8) (t : Fin 3) : e / 4 ≤ pt e s d t := by
  have hs2 : s ^ 2 ≤ 1 / 64 := by nlinarith
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  fin_cases t
  · change e / 4 ≤ (1 - (e + s) - s ^ 2 - d) / 2
    linarith
  · change e / 4 ≤ (1 - (e + s) + s ^ 2 + d) / 2
    linarith
  · change e / 4 ≤ e + s
    linarith

/-- No line passes between three pairs of twins: if a functional is nonnegative at three points of
the curve and nonpositive at their twins, it vanishes. -/
theorem three_twins {e dl δ a b c : ℝ} (hδ : 0 < δ) (hdl : 0 < dl) (hdl' : 6 * dl ≤ δ ^ 3)
    (hab : δ ≤ |a - b|) (hbc : δ ≤ |b - c|) (hca : δ ≤ |c - a|)
    (hab1 : |a - b| ≤ 1) (hbc1 : |b - c| ≤ 1) (hca1 : |c - a| ≤ 1) (o : Fin 3 → ℝ)
    (ha : 0 ≤ payoff o (pt e a 0)) (ha' : payoff o (pt e a dl) ≤ 0)
    (hb : 0 ≤ payoff o (pt e b 0)) (hb' : payoff o (pt e b dl) ≤ 0)
    (hc : 0 ≤ payoff o (pt e c 0)) (hc' : payoff o (pt e c dl) ≤ 0) : o = 0 := by
  -- `payoff o (pt e s d) = α + γ s - β (s² + d)`
  obtain ⟨α, hα⟩ : ∃ α, α = (o 0 + o 1) * (1 - e) / 2 + o 2 * e := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = o 2 - (o 0 + o 1) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (o 0 - o 1) / 2 := ⟨_, rfl⟩
  have hp : ∀ s d, payoff o (pt e s d) = α + γ * s - β * (s ^ 2 + d) := by
    intro s d
    rw [payoff_three, hα, hγ, hβ]
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hp] at ha ha' hb hb' hc hc'
  obtain ⟨ga, hga⟩ : ∃ ga, ga = α + γ * a - β * a ^ 2 := ⟨_, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ gb, gb = α + γ * b - β * b ^ 2 := ⟨_, rfl⟩
  obtain ⟨gc, hgc⟩ : ∃ gc, gc = α + γ * c - β * c ^ 2 := ⟨_, rfl⟩
  have ga0 : 0 ≤ ga := by rw [hga]; linarith
  have gb0 : 0 ≤ gb := by rw [hgb]; linarith
  have gc0 : 0 ≤ gc := by rw [hgc]; linarith
  have ga1 : ga ≤ β * dl := by rw [hga]; linarith
  have gb1 : gb ≤ β * dl := by rw [hgb]; linarith
  have gc1 : gc ≤ β * dl := by rw [hgc]; linarith
  have hβ0 : 0 ≤ β := by
    by_contra h
    have : β * dl < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hdl
    linarith
  have key : ga * (b - c) + gb * (c - a) + gc * (a - b) = β * ((a - b) * (b - c) * (c - a)) := by
    rw [hga, hgb, hgc]; ring
  have hR : |β * ((a - b) * (b - c) * (c - a))| ≤ 3 * (β * dl) := by
    rw [← key]
    have A : ∀ g d : ℝ, 0 ≤ g → g ≤ β * dl → |d| ≤ 1 → |g * d| ≤ β * dl := by
      intro g d h1 h2 h3
      rw [abs_mul, abs_of_nonneg h1]
      calc g * |d| ≤ g * 1 := mul_le_mul_of_nonneg_left h3 h1
        _ ≤ β * dl := by rw [mul_one]; exact h2
    have t1 := A ga (b - c) ga0 ga1 hbc1
    have t2 := A gb (c - a) gb0 gb1 hca1
    have t3 := A gc (a - b) gc0 gc1 hab1
    have t4 := abs_add_le (ga * (b - c) + gb * (c - a)) (gc * (a - b))
    have t5 := abs_add_le (ga * (b - c)) (gb * (c - a))
    linarith
  have hL : β * δ ^ 3 ≤ |β * ((a - b) * (b - c) * (c - a))| := by
    rw [abs_mul, abs_of_nonneg hβ0, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hβ0
    have h1 : δ * δ ≤ |a - b| * |b - c| := mul_le_mul hab hbc hδ.le (abs_nonneg _)
    calc δ ^ 3 = δ * δ * δ := by ring
      _ ≤ |a - b| * |b - c| * |c - a| :=
          mul_le_mul h1 hca hδ.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hβz : β = 0 := by
    have h1 : β * (6 * dl) ≤ β * δ ^ 3 := mul_le_mul_of_nonneg_left hdl' hβ0
    have h2 : β * dl ≤ 0 := by linarith
    have h3 : β ≤ 0 := by
      by_contra h
      have := mul_pos (not_le.1 h) hdl
      linarith
    linarith
  have hga0 : ga = 0 := by
    have : β * dl = 0 := by rw [hβz, zero_mul]
    linarith
  have hgb0 : gb = 0 := by
    have : β * dl = 0 := by rw [hβz, zero_mul]
    linarith
  have hγz : γ = 0 := by
    have h1 : γ * (a - b) = 0 := by
      have e1 := hga.symm.trans hga0
      have e2 := hgb.symm.trans hgb0
      rw [hβz] at e1 e2
      linarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · rw [h, abs_zero] at hab
      linarith
  have hαz : α = 0 := by
    have e1 := hga.symm.trans hga0
    rw [hβz, hγz] at e1
    linarith
  have o01 : o 0 = o 1 := by linarith
  have o2 : o 2 = o 0 := by linarith
  have o0 : o 0 = 0 := by
    rw [hαz, o2, ← o01] at hα
    linarith
  funext t
  fin_cases t
  · exact o0
  · change o 1 = 0
    linarith
  · change o 2 = 0
    linarith

/-- Opinions: `m` points, their twins, the three vertices. -/
abbrev Op (m : ℕ) := Fin m ⊕ (Fin m ⊕ Fin 3)

/-- The parameter of the `i`-th pair. -/
noncomputable def par (e : ℝ) (m : ℕ) (i : Fin m) : ℝ := e / (2 * m) * i

/-- The vertex `t` of the triangle. -/
noncomputable def vert (t : Fin 3) : Fin 3 → ℝ := fun u => if u = t then 1 else 0

noncomputable def opin (e dl : ℝ) (m : ℕ) : Op m → Fin 3 → ℝ
  | .inl i => pt e (par e m i) 0
  | .inr (.inl i) => pt e (par e m i) dl
  | .inr (.inr t) => vert t

/-- The share of the twin weight put on the curve: the second truth only. -/
noncomputable def low (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun u => if u = 1 then y 1 else 0

noncomputable def wt (e w : ℝ) (m : ℕ) : Op m → Fin 3 → ℝ
  | .inl i => fun u => (1 - w) / m * low (pt e (par e m i) 0) u
  | .inr (.inl i) => fun u =>
      (1 - w) / m * (pt e (par e m i) 0 u - low (pt e (par e m i) 0) u)
  | .inr (.inr t) => fun u => w / 3 * vert t u

theorem payoff_vert (o : Fin 3 → ℝ) (t : Fin 3) : payoff o (vert t) = o t := by
  unfold payoff vert
  simp

theorem payoff_smul (o y : Fin 3 → ℝ) (c : ℝ) : payoff o (fun u => c * y u) = c * payoff o y := by
  simp only [payoff_three]; ring

theorem payoff_sub_left (o o' y : Fin 3 → ℝ) :
    payoff (fun u => o u - o' u) y = payoff o y - payoff o' y := by
  simp only [payoff_three]; ring

theorem payoff_sub_right (o y y' : Fin 3 → ℝ) :
    payoff o (fun u => y u - y' u) = payoff o y - payoff o y' := by
  simp only [payoff_three]; ring

theorem payoff_low (o y : Fin 3 → ℝ) : payoff o (low y) = o 1 * y 1 := by
  unfold payoff low
  simp

section

variable {e w dl : ℝ} {m : ℕ}

theorem par_nonneg (he : 0 < e) (i : Fin m) : 0 ≤ par e m i := by
  unfold par; positivity

theorem m_pos (i : Fin m) : (0 : ℝ) < m := by
  have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
  exact_mod_cast this

theorem par_le (he : 0 < e) (i : Fin m) : par e m i ≤ e / 2 := by
  have hm := m_pos i
  have hi : (i : ℝ) ≤ m := by exact_mod_cast i.2.le
  unfold par
  calc e / (2 * m) * i ≤ e / (2 * m) * m := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = e / 2 := by field_simp

theorem par_sep (he : 0 < e) {i j : Fin m} (hij : i ≠ j) :
    e / (2 * m) ≤ |par e m i - par e m j| := by
  have hm := m_pos i
  have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    omega
  have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs hne
  have h2 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by exact_mod_cast h1
  have h3 : par e m i - par e m j = e / (2 * m) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by
    unfold par; ring
  have h4 : 0 < e / (2 * m) := by positivity
  rw [h3, abs_mul, abs_of_pos h4]
  calc e / (2 * m) = e / (2 * m) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h4.le

theorem par_diff (he : 0 < e) (he4 : e ≤ 1 / 4) (i j : Fin m) :
    |par e m i - par e m j| ≤ 1 := by
  have h1 := par_nonneg he i
  have h2 := par_nonneg he j
  have h3 := par_le he i
  have h4 := par_le he j
  rw [abs_le]
  constructor <;> linarith

theorem opin_nonneg (he : 0 < e) (he4 : e ≤ 1 / 4) (hdl : 0 ≤ dl) (hdl8 : dl ≤ 1 / 8)
    (i : Op m) (t : Fin 3) : 0 ≤ opin e dl m i t := by
  rcases i with i | i | u
  · have := pt_ge he he4 (par_nonneg he i) (par_le he i) le_rfl (by norm_num) t
    change 0 ≤ pt e (par e m i) 0 t
    linarith
  · have := pt_ge he he4 (par_nonneg he i) (par_le he i) hdl hdl8 t
    change 0 ≤ pt e (par e m i) dl t
    linarith
  · change 0 ≤ if t = u then (1 : ℝ) else 0
    split_ifs <;> norm_num

theorem opin_sum (i : Op m) : ∑ t, opin e dl m i t = 1 := by
  rcases i with i | i | u
  · rw [Fin.sum_univ_three]; exact pt_sum _ _ _
  · rw [Fin.sum_univ_three]; exact pt_sum _ _ _
  · change (∑ t, if t = u then (1 : ℝ) else 0) = 1
    simp

theorem wt_nonneg (he : 0 < e) (he4 : e ≤ 1 / 4) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (i : Op m) (t : Fin 3) : 0 ≤ wt e w m i t := by
  have hu : 0 ≤ (1 - w) / m := div_nonneg (by linarith) (Nat.cast_nonneg m)
  rcases i with i | i | u
  · have h := pt_ge he he4 (par_nonneg he i) (par_le he i) le_rfl (by norm_num) 1
    refine mul_nonneg hu ?_
    unfold low
    split_ifs
    · linarith
    · exact le_rfl
  · have h := pt_ge he he4 (par_nonneg he i) (par_le he i) le_rfl (by norm_num) t
    refine mul_nonneg hu ?_
    unfold low
    split_ifs with ht
    · rw [ht, sub_self]
    · linarith
  · refine mul_nonneg (by linarith) ?_
    unfold vert
    split_ifs <;> norm_num

theorem sum_op (f : Op m → ℝ) :
    ∑ i, f i = (∑ i : Fin m, (f (.inl i) + f (.inr (.inl i)))) + ∑ t, f (.inr (.inr t)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_add_distrib, add_assoc]

theorem wt_sum (hm : 0 < m) : ∑ i : Op m, ∑ t, wt e w m i t = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [sum_op]
  have h1 : ∀ i : Fin m, (∑ t, wt e w m (.inl i) t) + ∑ t, wt e w m (.inr (.inl i)) t =
      (1 - w) / m := by
    intro i
    rw [← sum_add_distrib]
    have h2 : ∀ t, wt e w m (.inl i) t + wt e w m (.inr (.inl i)) t =
        (1 - w) / m * pt e (par e m i) 0 t := by
      intro t
      simp only [wt]; ring
    simp only [h2]
    rw [← mul_sum, Fin.sum_univ_three, pt_sum, mul_one]
  have h3 : ∀ t : Fin 3, ∑ u, wt e w m (.inr (.inr t)) u = w / 3 := by
    intro t
    simp only [wt, vert]
    rw [← mul_sum]
    simp
  simp only [h1, h3]
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- The construction passes every problem with at most `k` options. -/
theorem passes (he : 0 < e) (he4 : e ≤ 1 / 4) (hw : 0 < w) (hw1 : w ≤ 1) (hdl : 0 < dl)
    (hdl8 : dl ≤ 1 / 8) (hdl' : 6 * dl ≤ (e / (2 * m)) ^ 3) {k : ℕ} (hm0 : 0 < m)
    (hm : 24 * (k : ℝ) ^ 2 ≤ w * e * m) {n : ℕ} (hn : n ≤ k) (o : Fin n → Fin 3 → ℝ)
    (s : Op m → Fin n)
    (hs : ∀ i l, payoff (o l) (opin e dl m i) ≤ payoff (o (s i)) (opin e dl m i)) (j : Fin n) :
    ∑ i, payoff (o j) (wt e w m i) ≤ ∑ i, payoff (o (s i)) (wt e w m i) := by
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  -- subtract the rival
  let l : Op m → Fin 3 → ℝ := fun i u => o (s i) u - o j u
  let f : Fin 3 → ℝ := fun t => o (s (.inr (.inr t))) t - o j t
  have hf : ∀ i t, l i t ≤ f t := by
    intro i t
    have h := hs (.inr (.inr t)) (s i)
    change payoff (o (s i)) (vert t) ≤ payoff (o (s (.inr (.inr t)))) (vert t) at h
    rw [payoff_vert, payoff_vert] at h
    change o (s i) t - o j t ≤ o (s (.inr (.inr t))) t - o j t
    linarith
  have hf0 : ∀ t, 0 ≤ f t := by
    intro t
    have h := hs (.inr (.inr t)) j
    change payoff (o j) (vert t) ≤ payoff (o (s (.inr (.inr t)))) (vert t) at h
    rw [payoff_vert, payoff_vert] at h
    change 0 ≤ o (s (.inr (.inr t))) t - o j t
    linarith
  obtain ⟨F, hF⟩ : ∃ F, F = f 0 + f 1 + f 2 := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; linarith [hf0 0, hf0 1, hf0 2]
  have hlF : ∀ i t, l i t ≤ F := by
    intro i t
    have h := hf i t
    fin_cases t
    · change l i 0 ≤ F; change l i 0 ≤ f 0 at h; linarith [hf0 1, hf0 2]
    · change l i 1 ≤ F; change l i 1 ≤ f 1 at h; linarith [hf0 0, hf0 2]
    · change l i 2 ≤ F; change l i 2 ≤ f 2 at h; linarith [hf0 0, hf0 1]
  have hl0 : ∀ i, 0 ≤ payoff (l i) (opin e dl m i) := by
    intro i
    have h := hs i j
    change 0 ≤ payoff (fun u => o (s i) u - o j u) (opin e dl m i)
    rw [payoff_sub_left]
    linarith
  -- a chosen option is nowhere much worse than the rival
  have hlow : ∀ (y z : Fin 3 → ℝ), (∀ t, e / 4 ≤ y t) → y 0 + y 1 + y 2 = 1 →
      (∀ t, z t ≤ F) → 0 ≤ payoff z y → ∀ t, -(4 * F / e) ≤ z t := by
    intro y z hy hy1 hz hzy t
    rw [payoff_three] at hzy
    have hy0 : ∀ t, 0 ≤ y t := fun t => by linarith [hy t]
    have b : ∀ t, z t * y t ≤ F * y t := fun t => mul_le_mul_of_nonneg_right (hz t) (hy0 t)
    have hyF : ∀ t, F * y t ≤ F := by
      intro t
      have : y t ≤ 1 := by
        fin_cases t
        · change y 0 ≤ 1; linarith [hy0 1, hy0 2]
        · change y 1 ≤ 1; linarith [hy0 0, hy0 2]
        · change y 2 ≤ 1; linarith [hy0 0, hy0 1]
      nlinarith
    have hFsum : F * y 0 + F * y 1 + F * y 2 = F := by
      rw [← mul_add, ← mul_add, hy1, mul_one]
    have hFy : ∀ t, 0 ≤ F * y t := fun t => mul_nonneg hF0 (hy0 t)
    have hzt : -F ≤ z t * y t := by
      have b0 := b 0
      have b1 := b 1
      have b2 := b 2
      have c0 := hFy 0
      have c1 := hFy 1
      have c2 := hFy 2
      fin_cases t
      · change -F ≤ z 0 * y 0; linarith
      · change -F ≤ z 1 * y 1; linarith
      · change -F ≤ z 2 * y 2; linarith
    rcases le_or_gt 0 (z t) with h | h
    · have : 0 ≤ 4 * F / e := by positivity
      linarith
    · have h1 : z t * y t ≤ z t * (e / 4) := mul_le_mul_of_nonpos_left (hy t) h.le
      have h2 : -F ≤ z t * (e / 4) := hzt.trans h1
      have h3 : -(4 * F) ≤ z t * e := by linarith
      rw [← neg_div, div_le_iff₀ he]
      exact h3
  let q : Fin m → Fin 3 → ℝ := fun i => pt e (par e m i) 0
  have hq : ∀ i t, e / 4 ≤ q i t := fun i t =>
    pt_ge he he4 (par_nonneg he i) (par_le he i) le_rfl (by norm_num) t
  have hq' : ∀ i t, e / 4 ≤ pt e (par e m i) dl t := fun i t =>
    pt_ge he he4 (par_nonneg he i) (par_le he i) hdl.le hdl8 t
  have hA : ∀ i t, -(4 * F / e) ≤ l (.inl i) t := fun i =>
    hlow (q i) _ (hq i) (pt_sum _ _ _) (hlF _) (hl0 (.inl i))
  have hB : ∀ i t, -(4 * F / e) ≤ l (.inr (.inl i)) t := fun i =>
    hlow (pt e (par e m i) dl) _ (hq' i) (pt_sum _ _ _) (hlF _) (hl0 (.inr (.inl i)))
  -- the pairs the problem separates
  let bad : Finset (Fin m) := univ.filter fun i => l (.inl i) ≠ l (.inr (.inl i))
  have hbad : bad.card ≤ 2 * k ^ 2 := by
    have h1 : bad.card ≤ 2 * (univ : Finset (Fin n × Fin n)).card := by
      refine card_le_mul_card_image_of_maps_to
        (f := fun i => (s (.inl i), s (.inr (.inl i)))) (fun i _ => mem_univ _) 2 ?_
      rintro ⟨a, b⟩ -
      by_contra hcon
      obtain ⟨i, hi, i', hi', i'', hi'', n1, n2, n3⟩ := two_lt_card.1 (not_le.1 hcon)
      simp only [bad, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hi hi' hi''
      have sep : ∀ i : Fin m, s (.inl i) = a → s (.inr (.inl i)) = b →
          0 ≤ payoff (fun u => o a u - o b u) (pt e (par e m i) 0) ∧
          payoff (fun u => o a u - o b u) (pt e (par e m i) dl) ≤ 0 := by
        intro i h1 h2
        have g1 := hs (.inl i) b
        have g2 := hs (.inr (.inl i)) a
        rw [h1] at g1
        rw [h2] at g2
        change payoff (o b) (pt e (par e m i) 0) ≤ payoff (o a) (pt e (par e m i) 0) at g1
        change payoff (o a) (pt e (par e m i) dl) ≤ payoff (o b) (pt e (par e m i) dl) at g2
        rw [payoff_sub_left, payoff_sub_left]
        constructor <;> linarith
      have s1 := sep i hi.2.1 hi.2.2
      have s2 := sep i' hi'.2.1 hi'.2.2
      have s3 := sep i'' hi''.2.1 hi''.2.2
      have hz := three_twins (e := e) (δ := e / (2 * m)) (by positivity) hdl hdl'
        (par_sep he n1) (par_sep he n3) (par_sep he n2.symm)
        (par_diff he he4 _ _) (par_diff he he4 _ _) (par_diff he he4 _ _)
        (fun u => o a u - o b u) s1.1 s1.2 s2.1 s2.2 s3.1 s3.2
      apply hi.1
      funext u
      have := congrFun hz u
      simp only [Pi.zero_apply] at this
      change o (s (.inl i)) u - o j u = o (s (.inr (.inl i))) u - o j u
      rw [hi.2.1, hi.2.2]
      linarith
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : n * n ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn hn
    omega
  have hbadr : (bad.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by exact_mod_cast hbad
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - w) / m := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hmr.le
  have hpair : ∀ i : Fin m, (if i ∈ bad then -(c * (4 * F / e)) else 0) ≤
      payoff (l (.inl i)) (wt e w m (.inl i)) +
        payoff (l (.inr (.inl i))) (wt e w m (.inr (.inl i))) := by
    intro i
    have e1 : payoff (l (.inl i)) (wt e w m (.inl i)) = c * (l (.inl i) 1 * q i 1) := by
      change payoff (l (.inl i)) (fun u => (1 - w) / m * low (pt e (par e m i) 0) u) = _
      rw [payoff_smul, payoff_low, hc]
    have e2 : payoff (l (.inr (.inl i))) (wt e w m (.inr (.inl i))) =
        c * (l (.inr (.inl i)) 0 * q i 0 + l (.inr (.inl i)) 2 * q i 2) := by
      change payoff (l (.inr (.inl i))) (fun u => (1 - w) / m *
        (pt e (par e m i) 0 u - low (pt e (par e m i) 0) u)) = _
      rw [payoff_smul, payoff_sub_right, payoff_low, payoff_three, hc]
      ring
    rw [e1, e2, ← mul_add]
    split_ifs with hi
    · rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have hq0 : ∀ t, 0 ≤ q i t := fun t => by linarith [hq i t]
      have g1 := mul_le_mul_of_nonneg_right (hA i 1) (hq0 1)
      have g2 := mul_le_mul_of_nonneg_right (hB i 0) (hq0 0)
      have g3 := mul_le_mul_of_nonneg_right (hB i 2) (hq0 2)
      have g4 : q i 0 + q i 1 + q i 2 = 1 := pt_sum _ _ _
      have g5 : -(4 * F / e) * q i 1 + -(4 * F / e) * q i 0 + -(4 * F / e) * q i 2 =
          -(4 * F / e) := by
        calc _ = -(4 * F / e) * (q i 0 + q i 1 + q i 2) := by ring
          _ = _ := by rw [g4, mul_one]
      linarith
    · have heq : l (.inl i) = l (.inr (.inl i)) := by
        by_contra h
        exact hi (mem_filter.2 ⟨mem_univ _, h⟩)
      refine mul_nonneg hc0 ?_
      have h := hl0 (.inl i)
      change 0 ≤ payoff (l (.inl i)) (q i) at h
      rw [payoff_three] at h
      rw [← heq]
      linarith
  have hvert : ∀ t : Fin 3, payoff (l (.inr (.inr t))) (wt e w m (.inr (.inr t))) =
      w / 3 * f t := by
    intro t
    change payoff (l (.inr (.inr t))) (fun u => w / 3 * vert t u) = _
    rw [payoff_smul, payoff_vert]
  have hpairs := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hpair i
  have hL : (∑ i : Fin m, if i ∈ bad then -(c * (4 * F / e)) else 0) =
      -(bad.card * (c * (4 * F / e))) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    ring
  have htot : 0 ≤ ∑ i, payoff (l i) (wt e w m i) := by
    rw [sum_op]
    simp only [hvert]
    rw [← mul_sum, Fin.sum_univ_three, ← hF]
    rw [hL] at hpairs
    have hc1 : c ≤ 1 / m := by
      rw [hc]
      exact div_le_div_of_nonneg_right (by linarith) hmr.le
    have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by positivity
    have hFe : 0 ≤ 4 * F / e := by positivity
    have b1 : (bad.card : ℝ) * (c * (4 * F / e)) ≤ 2 * (k : ℝ) ^ 2 * (1 / m * (4 * F / e)) :=
      mul_le_mul hbadr (mul_le_mul_of_nonneg_right hc1 hFe) (mul_nonneg hc0 hFe) hk0
    have b2 : 2 * (k : ℝ) ^ 2 * (1 / m * (4 * F / e)) ≤ w / 3 * F := by
      have : 2 * (k : ℝ) ^ 2 * (1 / m * (4 * F / e)) =
          24 * (k : ℝ) ^ 2 * F / (3 * (e * m)) := by
        field_simp
        ring
      rw [this, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hm hF0
      calc _ ≤ w * e * m * F := this
        _ = _ := by ring
    linarith
  have hfin : ∑ i, payoff (l i) (wt e w m i) =
      ∑ i, payoff (o (s i)) (wt e w m i) - ∑ i, payoff (o j) (wt e w m i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => payoff_sub_left _ _ _
  linarith

/-! ### The problem that loses -/

/-- Option `0` is the rival; option `i + 1` is the `i`-th tangent, raised by `η`. All are scaled by
`c`, and one unit is added at the second truth. -/
noncomputable def opt (e η c : ℝ) (m : ℕ) : Fin (m + 1) → Fin 3 → ℝ :=
  Fin.cons (fun u => if u = 1 then 1 else 0)
    fun i u => c * (tg e (par e m i) u + η) + if u = 1 then 1 else 0

theorem payoff_opt_zero (e η c : ℝ) (x : Fin 3 → ℝ) : payoff (opt e η c m 0) x = x 1 := by
  simp [opt, payoff]

theorem payoff_opt_succ (e η c : ℝ) (i : Fin m) (x : Fin 3 → ℝ) :
    payoff (opt e η c m i.succ) x =
      c * (payoff (tg e (par e m i)) x + η * (x 0 + x 1 + x 2)) + x 1 := by
  rw [payoff_three, payoff_three]
  simp [opt]
  ring

/-- The unique recommendation. -/
noncomputable def strat (m : ℕ) (hm : 0 < m) : Op m → Fin (m + 1)
  | .inl i => i.succ
  | .inr (.inl _) => 0
  | .inr (.inr t) =>
      if t = 0 then (⟨0, hm⟩ : Fin m).succ
      else if t = 1 then 0
      else (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ

theorem strat_best (he : 0 < e) (he4 : e ≤ 1 / 4) {η c : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hηdl : η < dl) (hdl8 : dl ≤ 1 / 8) (hm : 0 < m) (i : Op m) (l : Fin (m + 1))
    (hl : l ≠ strat m hm i) :
    payoff (opt e η c m l) (opin e dl m i) <
      payoff (opt e η c m (strat m hm i)) (opin e dl m i) := by
  -- reduce to comparisons of `payoff (tg _) + η`
  have hsum : ∀ i : Op m, opin e dl m i 0 + opin e dl m i 1 + opin e dl m i 2 = 1 := fun i => by
    rw [← Fin.sum_univ_three]; exact opin_sum i
  have val : ∀ a : Fin m, payoff (opt e η c m a.succ) (opin e dl m i) =
      c * (payoff (tg e (par e m a)) (opin e dl m i) + η) + opin e dl m i 1 := by
    intro a
    rw [payoff_opt_succ, hsum, mul_one]
  have ss : ∀ a b : Fin m, payoff (tg e (par e m a)) (opin e dl m i) <
      payoff (tg e (par e m b)) (opin e dl m i) →
      payoff (opt e η c m a.succ) (opin e dl m i) <
        payoff (opt e η c m b.succ) (opin e dl m i) := by
    intro a b h
    rw [val, val]
    have := mul_lt_mul_of_pos_left h hc
    linarith
  have zs : ∀ b : Fin m, 0 < payoff (tg e (par e m b)) (opin e dl m i) + η →
      payoff (opt e η c m 0) (opin e dl m i) <
        payoff (opt e η c m b.succ) (opin e dl m i) := by
    intro b h
    rw [val, payoff_opt_zero]
    have := mul_pos hc h
    linarith
  have sz : ∀ a : Fin m, payoff (tg e (par e m a)) (opin e dl m i) + η < 0 →
      payoff (opt e η c m a.succ) (opin e dl m i) <
        payoff (opt e η c m 0) (opin e dl m i) := by
    intro a h
    rw [val, payoff_opt_zero]
    have := mul_neg_of_pos_of_neg hc h
    linarith
  have hδ : 0 < e / (2 * (m : ℝ)) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hmono : ∀ a b : Fin m, a < b → par e m a < par e m b := by
    intro a b h
    unfold par
    refine mul_lt_mul_of_pos_left ?_ hδ
    exact_mod_cast h
  rcases i with i | i | t
  · change l ≠ i.succ at hl
    change payoff _ _ < payoff (opt e η c m i.succ) _
    have hi : payoff (tg e (par e m i)) (opin e dl m (.inl i)) = 0 := by
      change payoff (tg e (par e m i)) (pt e (par e m i) 0) = 0
      rw [payoff_tg]; ring
    induction l using Fin.cases with
    | zero => exact zs i (by rw [hi]; linarith)
    | succ a =>
      have ha : a ≠ i := fun h => hl (by rw [h])
      refine ss a i ?_
      rw [hi]
      change payoff (tg e (par e m a)) (pt e (par e m i) 0) < 0
      rw [payoff_tg]
      have h1 := lt_of_lt_of_le hδ (par_sep he (Ne.symm ha))
      have h2 : 0 < (par e m i - par e m a) ^ 2 := by
        rw [← sq_abs]; positivity
      linarith
  · change l ≠ 0 at hl
    change payoff _ _ < payoff (opt e η c m 0) _
    induction l using Fin.cases with
    | zero => exact absurd rfl hl
    | succ a =>
      refine sz a ?_
      change payoff (tg e (par e m a)) (pt e (par e m i) dl) + η < 0
      rw [payoff_tg]
      have := sq_nonneg (par e m i - par e m a)
      linarith
  · have hv : ∀ a : Fin m, payoff (tg e (par e m a)) (opin e dl m (.inr (.inr t))) =
        tg e (par e m a) t := fun a => payoff_vert _ _
    have p0 := fun a : Fin m => par_nonneg he a
    have p1 := fun a : Fin m => par_le he a
    fin_cases t
    · change l ≠ (⟨0, hm⟩ : Fin m).succ at hl
      change payoff _ _ < payoff (opt e η c m (⟨0, hm⟩ : Fin m).succ) _
      induction l using Fin.cases with
      | zero =>
        refine zs _ ?_
        rw [hv]
        change 0 < 1 - 2 * par e m _ * e - par e m _ ^ 2 + η
        have a0 := p0 ⟨0, hm⟩
        have a1 := p1 ⟨0, hm⟩
        nlinarith
      | succ a =>
        refine ss a _ ?_
        rw [hv, hv]
        change 1 - 2 * par e m a * e - par e m a ^ 2 <
          1 - 2 * par e m ⟨0, hm⟩ * e - par e m ⟨0, hm⟩ ^ 2
        have hlt : (⟨0, hm⟩ : Fin m) < a := by
          have : a ≠ ⟨0, hm⟩ := fun h => hl (by rw [h])
          rw [Fin.lt_def]
          have h2 : (a : ℕ) ≠ 0 := fun h => this (Fin.ext h)
          exact Nat.pos_of_ne_zero h2
        have h1 := hmono _ _ hlt
        have a0 := p0 ⟨0, hm⟩
        have h3 : par e m ⟨0, hm⟩ * e < par e m a * e := mul_lt_mul_of_pos_right h1 he
        have h4 : par e m ⟨0, hm⟩ ^ 2 < par e m a ^ 2 := by nlinarith
        linarith
    · change l ≠ 0 at hl
      change payoff _ _ < payoff (opt e η c m 0) _
      induction l using Fin.cases with
      | zero => exact absurd rfl hl
      | succ a =>
        refine sz a ?_
        rw [hv]
        change -1 - 2 * par e m a * e - par e m a ^ 2 + η < 0
        have a0 := p0 a
        nlinarith [mul_nonneg a0 he.le, sq_nonneg (par e m a)]
    · change l ≠ (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ at hl
      change payoff _ _ <
        payoff (opt e η c m (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ) _
      have low2 : ∀ a b : Fin m, a < b → 2 * par e m a * (1 - e) - par e m a ^ 2 <
          2 * par e m b * (1 - e) - par e m b ^ 2 := by
        intro a b h
        have h1 := hmono _ _ h
        have e1 := p1 a
        have e2 := p1 b
        have h2 : 0 < (par e m b - par e m a) *
            (2 * (1 - e) - (par e m a + par e m b)) :=
          mul_pos (by linarith) (by linarith)
        linarith [show (par e m b - par e m a) * (2 * (1 - e) - (par e m a + par e m b)) =
          (2 * par e m b * (1 - e) - par e m b ^ 2) -
            (2 * par e m a * (1 - e) - par e m a ^ 2) by ring]
      induction l using Fin.cases with
      | zero =>
        refine zs _ ?_
        rw [hv]
        change 0 < 2 * par e m _ * (1 - e) - par e m _ ^ 2 + η
        have a0 := p0 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        have a1 := p1 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        nlinarith
      | succ a =>
        refine ss a _ ?_
        rw [hv, hv]
        refine low2 a ⟨m - 1, _⟩ ?_
        have h1 : a ≠ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := fun h => hl (by rw [h])
        have h2 : (a : ℕ) ≠ m - 1 := fun h => h1 (Fin.ext h)
        rw [Fin.lt_def]
        have := a.2
        change (a : ℕ) < m - 1
        omega

theorem opt_mem (he : 0 < e) (he4 : e ≤ 1 / 4) {η c : ℝ} (hη : 0 < η) (hη' : η ≤ e)
    (hc : c = 1 / (1 + 2 * e)) (l : Fin (m + 1)) (u : Fin 3) :
    0 ≤ opt e η c m l u ∧ opt e η c m l u ≤ 1 := by
  have h12 : (0 : ℝ) < 1 + 2 * e := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c * (1 + 2 * e) = 1 := by rw [hc]; field_simp
  induction l using Fin.cases with
  | zero =>
    change 0 ≤ (if u = 1 then (1 : ℝ) else 0) ∧ (if u = 1 then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  | succ a =>
    have p0 := par_nonneg he a
    have p1 := par_le he a
    have hb : ∀ y, 0 ≤ y → y ≤ 1 + 2 * e → 0 ≤ c * y ∧ c * y ≤ 1 := by
      intro y h0 h1
      refine ⟨mul_nonneg hc0.le h0, ?_⟩
      rw [← hc1]
      exact mul_le_mul_of_nonneg_left h1 hc0.le
    fin_cases u
    · have := hb (1 - 2 * par e m a * e - par e m a ^ 2 + η) (by nlinarith) (by nlinarith)
      simpa [opt, tg] using this
    · have := hb (1 + 2 * par e m a * e + par e m a ^ 2 - η) (by nlinarith) (by nlinarith)
      have e1 : opt e η c m a.succ 1 =
          1 - c * (1 + 2 * par e m a * e + par e m a ^ 2 - η) := by
        simp [opt, tg]; ring
      change 0 ≤ opt e η c m a.succ 1 ∧ opt e η c m a.succ 1 ≤ 1
      rw [e1]
      constructor <;> linarith [this.1, this.2]
    · have := hb (2 * par e m a * (1 - e) - par e m a ^ 2 + η) (by nlinarith) (by nlinarith)
      simpa [opt, tg] using this

/-- The loss. -/
theorem loss_ge (he : 0 < e) (he4 : e ≤ 1 / 4) (hw : 0 < w) (hw1 : w ≤ 1) {η c : ℝ} (hη : 0 < η)
    (hη' : η ≤ e) (hc : c = 1 / (1 + 2 * e)) (hm : 0 < m) :
    c * (1 / 2 - 2 * e - 2 * w) ≤
      ∑ i, payoff (opt e η c m 0) (wt e w m i) -
        ∑ i, payoff (opt e η c m (strat m hm i)) (wt e w m i) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [← sum_sub_distrib, sum_op]
  have hpair : ∀ i : Fin m, (1 - w) / m * (c * (1 / 2 - 3 / 2 * e)) ≤
      (payoff (opt e η c m 0) (wt e w m (.inl i)) -
        payoff (opt e η c m (strat m hm (.inl i))) (wt e w m (.inl i))) +
      (payoff (opt e η c m 0) (wt e w m (.inr (.inl i))) -
        payoff (opt e η c m (strat m hm (.inr (.inl i)))) (wt e w m (.inr (.inl i)))) := by
    intro i
    have p0 := par_nonneg he i
    have p1 := par_le he i
    have e2 : payoff (opt e η c m 0) (wt e w m (.inr (.inl i))) -
        payoff (opt e η c m (strat m hm (.inr (.inl i)))) (wt e w m (.inr (.inl i))) = 0 :=
      sub_self _
    have e1 : payoff (opt e η c m 0) (wt e w m (.inl i)) -
        payoff (opt e η c m (strat m hm (.inl i))) (wt e w m (.inl i)) =
        (1 - w) / m * (c * ((1 + 2 * par e m i * e + par e m i ^ 2 - η) *
          ((1 - (e + par e m i) + par e m i ^ 2) / 2))) := by
      change payoff (opt e η c m 0) (fun u => (1 - w) / m * low (pt e (par e m i) 0) u) -
        payoff (opt e η c m i.succ) (fun u => (1 - w) / m * low (pt e (par e m i) 0) u) = _
      rw [payoff_smul, payoff_smul, payoff_low, payoff_low]
      simp [opt, tg, pt]
      ring
    rw [e2, e1, add_zero]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0.le)
      (div_nonneg (by linarith) hmr.le)
    have h1 : 1 - e ≤ 1 + 2 * par e m i * e + par e m i ^ 2 - η := by
      nlinarith [mul_nonneg p0 he.le, sq_nonneg (par e m i)]
    have h2 : (1 - 3 / 2 * e) / 2 ≤ (1 - (e + par e m i) + par e m i ^ 2) / 2 := by
      nlinarith [sq_nonneg (par e m i)]
    have h3 : (1 - e) * ((1 - 3 / 2 * e) / 2) ≤
        (1 + 2 * par e m i * e + par e m i ^ 2 - η) *
          ((1 - (e + par e m i) + par e m i ^ 2) / 2) :=
      mul_le_mul h1 h2 (by linarith) (by linarith)
    nlinarith
  have hpairs := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hpair i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hpairs
  have hL : (m : ℝ) * ((1 - w) / m * (c * (1 / 2 - 3 / 2 * e))) =
      (1 - w) * (c * (1 / 2 - 3 / 2 * e)) := by field_simp
  rw [hL] at hpairs
  have hvert : ∀ t : Fin 3, -(w / 3 * (c * (1 + 2 * e))) ≤
      payoff (opt e η c m 0) (wt e w m (.inr (.inr t))) -
        payoff (opt e η c m (strat m hm (.inr (.inr t)))) (wt e w m (.inr (.inr t))) := by
    intro t
    change _ ≤ payoff (opt e η c m 0) (fun u => w / 3 * vert t u) -
      payoff (opt e η c m (strat m hm (.inr (.inr t)))) (fun u => w / 3 * vert t u)
    rw [payoff_smul, payoff_smul, payoff_vert, payoff_vert]
    have h1 := (opt_mem (m := m) he he4 hη hη' hc 0 t).1
    have h2 := (opt_mem (m := m) he he4 hη hη' hc (strat m hm (.inr (.inr t))) t).2
    have h3 : c * (1 + 2 * e) = 1 := by rw [hc]; field_simp
    rw [h3, mul_one, ← mul_sub]
    have : w / 3 * (-1) ≤ w / 3 * (opt e η c m 0 t -
        opt e η c m (strat m hm (.inr (.inr t))) t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hverts := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin 3))) => hvert t
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hverts
  push_cast at hverts
  refine le_trans ?_ (add_le_add hpairs hverts)
  have : c * (1 / 2 - 2 * e - 2 * w) ≤
      c * ((1 - w) * (1 / 2 - 3 / 2 * e) - w * (1 + 2 * e)) := by
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    nlinarith [mul_pos hw he]
  calc _ ≤ _ := this
    _ = _ := by ring

end

end HalfLoss

open HalfLoss in
/-- **No bounded test of trust.** For every `k` and `ε > 0` there are an expert and a three-cell
question such that every problem with at most `k` options is passed, for every way of breaking
ties, yet in some problem with payoffs in `[0, 1]`, where the expert's recommendation is everywhere the
unique best option, following it loses at least `1/2 - ε` against a fixed option. -/
theorem exists_half_loss (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ (π : Credence (Fin 3 × Op m)) (P : Frame (Fin 3 × Op m)),
      ValueQKBeliefs k Prod.fst π P ∧
      ∃ (n : ℕ) (o : Fin n → Fin 3 → ℝ) (S : Fin 3 × Op m → Fin n) (j : Fin n), k < n ∧
        (∀ i u, 0 ≤ o i u ∧ o i u ≤ 1) ∧
        StrictlyRecommended P (fun i w => o i w.1) S ∧
        1 / 2 - ε ≤ expect π (fun w => o j w.1) -
          expect π (follow (fun i w => o i w.1) S) := by
  classical
  obtain ⟨e, he, he4, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 16 ∧ 8 * e ≤ ε :=
    ⟨min (1 / 16) (ε / 8), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 16 : ℝ) (ε / 8)]⟩
  have he4' : e ≤ 1 / 4 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (24 * (k : ℝ) ^ 2 / (e * e))
  obtain ⟨m, hmdef⟩ : ∃ m, m = M + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmk : 24 * (k : ℝ) ^ 2 ≤ e * e * m := by
    rw [div_le_iff₀ (by positivity)] at hM
    have h1 : (M : ℝ) ≤ m := by exact_mod_cast (by omega : M ≤ m)
    have h2 : (M : ℝ) * (e * e) ≤ m * (e * e) := mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hkm : k < m + 1 := by
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : e * e * m ≤ 1 * m := mul_le_mul_of_nonneg_right (by nlinarith) hmr.le
    have h3 : (k : ℝ) ≤ m := by nlinarith [sq_nonneg (k : ℝ)]
    have h4 : k ≤ m := by exact_mod_cast h3
    omega
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = e / (2 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδe : δ ≤ e := by
    rw [hδdef]
    refine div_le_self he.le ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    linarith
  obtain ⟨dl, hdldef⟩ : ∃ dl : ℝ, dl = δ ^ 3 / 6 := ⟨_, rfl⟩
  have hdl : 0 < dl := by rw [hdldef]; positivity
  have hdle : dl ≤ e := by
    have h1 : δ ^ 3 ≤ δ := by
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left this hδ.le
        _ = δ := mul_one _
    rw [hdldef]
    linarith
  have hdl8 : dl ≤ 1 / 8 := by linarith
  have hdl' : 6 * dl ≤ (e / (2 * m)) ^ 3 := by rw [← hδdef, hdldef]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (1 + 2 * e) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c * (1 + 2 * e) = 1 := by rw [hc]; field_simp
  have x0 := fun i t => opin_nonneg (m := m) he he4' hdl.le hdl8 i t
  have x1 := fun i => opin_sum (e := e) (dl := dl) (m := m) i
  have v0 := fun i t => wt_nonneg (m := m) he he4' he.le (by linarith : e ≤ 1) i t
  have v1 := wt_sum (e := e) (w := e) hm0
  have : Nonempty (Op m) := ⟨.inr (.inr 0)⟩
  refine ⟨m, dataPrior (wt e e m) v0 v1, dataFrame (opin e dl m) x0 x1, ?_, m + 1,
    opt e (dl / 2) c m, fun p => strat m hm0 p.2, 0, hkm, ?_, ?_, ?_⟩
  · refine valueQKBeliefs_data fun n hn o s hs j => ?_
    exact passes he he4' he (by linarith) hdl hdl8 hdl' hm0 hmk hn o s hs j
  · exact fun i u => opt_mem he he4' (by linarith) (by linarith) hc i u
  · intro p l hl
    rw [expect_dataFrame, expect_dataFrame]
    exact strat_best he he4' hc0 (by linarith) (by linarith) hdl8 hm0 p.2 l hl
  · have h1 := loss_ge (m := m) he he4' he (by linarith : e ≤ 1) (η := dl / 2) (c := c)
      (by linarith) (by linarith) hc hm0
    have e1 : expect (dataPrior (wt e e m) v0 v1) (fun p => opt e (dl / 2) c m 0 p.1) =
        ∑ i, payoff (opt e (dl / 2) c m 0) (wt e e m i) :=
      expect_dataPrior (fun _ => opt e (dl / 2) c m 0)
    have e2 : expect (dataPrior (wt e e m) v0 v1)
        (follow (fun i p => opt e (dl / 2) c m i p.1) fun p => strat m hm0 p.2) =
        ∑ i, payoff (opt e (dl / 2) c m (strat m hm0 i)) (wt e e m i) :=
      expect_dataPrior (fun i => opt e (dl / 2) c m (strat m hm0 i))
    rw [e1, e2]
    have h2 : 1 / 2 - 8 * e ≤ c * (1 / 2 - 2 * e - 2 * e) := by
      have h3 : 1 / 2 - 4 * e = c * ((1 / 2 - 4 * e) * (1 + 2 * e)) := by
        rw [mul_comm (1 / 2 - 4 * e), ← mul_assoc, hc1, one_mul]
      have h4 : c ≤ 1 := by
        rw [← hc1]
        nlinarith
      nlinarith
    linarith

/-- Passing every problem with at most `k` options never amounts to trust. -/
theorem valueQK_not_valueQMarginal (k : ℕ) :
    ∃ m : ℕ, ∃ (π : Credence (Fin 3 × HalfLoss.Op m)) (P : Frame (Fin 3 × HalfLoss.Op m)),
      ValueQK k Prod.fst π P ∧ ¬ ValueQMarginal Prod.fst π P := by
  obtain ⟨m, π, P, hV, n, o, S, j, -, -, hS, hl⟩ := exists_half_loss k (ε := 1 / 4) (by norm_num)
  refine ⟨m, π, P, hV.valueQK, fun h => ?_⟩
  have hO : ∀ i, QMeasurable (Prod.fst : Fin 3 × HalfLoss.Op m → Fin 3)
      (fun w => o i w.1) := fun i v w hvw => by simp only [hvw]
  have hrec : Recommended P (fun i w => o i w.1) S := by
    intro w l
    by_cases hlw : l = S w
    · rw [hlw]
    · exact (hS w l hlw).le
  have h1 := h n (fun i w => o i w.1) S hO (hS.dependsOnMarginal hO) hrec j
  norm_num at hl
  linarith

end TrustingExpert
