/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Taylor bounds that hold for every increment

A small power and `-log`, cut off near `0`, are each below their second-order Taylor polynomial plus
a cubic error, for increments of any size; so is any smooth function that is held constant outside
an interval. They are used for the mean after a Gaussian step
(`GaussianStep.lean`), and are not specific to this work.
-/

@[expose] public section

open Set

namespace TimeMonotoneODEs

theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have h₂ : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg u) 3]
  refine le_trans (le_of_eq ?_) (h.trans h₂)
  congr 1
  ring

theorem one_eighth_le_abs_cube {u : ℝ} (hu : 1 / 2 < |u|) : 1 / 8 ≤ |u| ^ 3 ∧ u ^ 2 ≤ 2 * |u| ^ 3 ∧
    |u| ≤ 4 * |u| ^ 3 := by
  have h₂ : 1 / 4 ≤ |u| ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  rw [← sq_abs]
  nlinarith

/-- A Taylor bound on a power, cut off at `0`. -/
theorem one_add_rpow_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (u : ℝ) :
    max (1 + u) 0 ^ p ≤ 1 + p * u - p * (1 - p) / 2 * u ^ 2 + 20 * |u| ^ 3 := by
  have hc : 0 ≤ |u| ^ 3 := by positivity
  rcases le_or_gt |u| (1 / 2) with hu | hu
  · have hu' := abs_le.mp hu
    have h₁ := abs_log_one_add_sub_le hu
    obtain ⟨l, hl⟩ : ∃ l, l = Real.log (1 + u) := ⟨_, rfl⟩
    rw [← hl] at h₁
    have h₁' := abs_le.mp h₁
    have hu₃ : |u| ^ 3 ≤ u ^ 2 / 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg |u|]
    have hu₂ : u ^ 2 ≤ |u| / 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    have he : |l - u| ≤ 3 / 2 * u ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hla : |l| ≤ 2 * |u| := by
      have := abs_add_le (l - u) u
      rw [sub_add_cancel] at this
      linarith
    have hsq : l ^ 2 ≤ u ^ 2 + 5 * |u| ^ 3 := by
      have h₂ : l ^ 2 = u ^ 2 + 2 * u * (l - u) + (l - u) ^ 2 := by ring
      have h₃ : u * (l - u) ≤ 3 / 2 * |u| ^ 3 := by
        calc u * (l - u) ≤ |u| * |l - u| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ |u| * (3 / 2 * u ^ 2) := by gcongr
          _ = 3 / 2 * |u| ^ 3 := by rw [← sq_abs]; ring
      have h₄ : (l - u) ^ 2 ≤ 9 / 8 * |u| ^ 3 := by
        calc (l - u) ^ 2 = |l - u| ^ 2 := (sq_abs _).symm
          _ ≤ (3 / 2 * u ^ 2) ^ 2 := by gcongr
          _ = 9 / 4 * |u| ^ 3 * |u| := by rw [← sq_abs u]; ring
          _ ≤ 9 / 4 * |u| ^ 3 * (1 / 2) := by gcongr
          _ = _ := by ring
      linarith
    have hz : |p * l| ≤ 2 * |u| := by
      rw [abs_mul, abs_of_pos hp]
      nlinarith [abs_nonneg l]
    have hexp := (abs_le.mp (Real.exp_bound (x := p * l) (by linarith) (n := 3) (by norm_num))).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hexp
    norm_num [Nat.factorial] at hexp
    have hz₃ : |p * l| ^ 3 ≤ 8 * |u| ^ 3 := by
      calc |p * l| ^ 3 ≤ (2 * |u|) ^ 3 := by gcongr
        _ = _ := by ring
    rw [← abs_mul] at hexp
    have hpow : max (1 + u) 0 ^ p = Real.exp (p * l) := by
      rw [max_eq_left (by linarith), Real.rpow_def_of_pos (by linarith), hl, mul_comm]
    rw [hpow]
    have h₅ : p * l ≤ p * (u - u ^ 2 / 2) + 2 * |u| ^ 3 := by nlinarith
    have h₆ : (p * l) ^ 2 / 2 ≤ p ^ 2 * u ^ 2 / 2 + 5 / 2 * |u| ^ 3 := by
      have hp₂ : p ^ 2 ≤ 1 := by nlinarith
      calc (p * l) ^ 2 / 2 = p ^ 2 * l ^ 2 / 2 := by ring
        _ ≤ p ^ 2 * (u ^ 2 + 5 * |u| ^ 3) / 2 := by gcongr
        _ ≤ _ := by nlinarith
    nlinarith
  · obtain ⟨-, h₂, h₃⟩ := one_eighth_le_abs_cube hu
    have h₄ : p * (1 - p) / 2 * u ^ 2 ≤ u ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg (p - 1 / 2)]
    rcases le_or_gt 0 (1 + u) with h | h
    · rw [max_eq_left h]
      linarith [rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ u) hp.le hp₁.le]
    · rw [max_eq_right h.le, Real.zero_rpow hp.ne']
      have : -|u| ≤ p * u := by
        rw [abs_of_neg (by linarith)]
        nlinarith
      linarith

/-- The same at any `r > 0`. -/
theorem rpow_add_le {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (s : ℝ) :
    max (r + s) 0 ^ p ≤ r ^ p + p * r ^ p / r * s + -(p * (1 - p) / 2 * r ^ p / r ^ 2) * s ^ 2 +
      20 * r ^ p / r ^ 3 * |s| ^ 3 := by
  have h₁ : max (r + s) 0 = r * max (1 + s / r) 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
  rw [h₁, Real.mul_rpow hr.le (le_max_right _ _)]
  refine (mul_le_mul_of_nonneg_left (one_add_rpow_le hp hp₁ (s / r)) (by positivity)).trans
    (le_of_eq ?_)
  rw [abs_div, abs_of_pos hr]
  field_simp
  ring

/-- A Taylor bound on `-log`, cut off at `d`. -/
theorem neg_log_max_le {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1 / 2) (u : ℝ) :
    -Real.log (max (1 + u) d) ≤ -u + u ^ 2 / 2 + (12 - 8 * Real.log d) * |u| ^ 3 := by
  have hlog : Real.log d ≤ 0 := Real.log_nonpos hd.le (by linarith)
  have hc : 0 ≤ |u| ^ 3 := by positivity
  rcases le_or_gt |u| (1 / 2) with hu | hu
  · have hu' := abs_le.mp hu
    rw [max_eq_left (by linarith)]
    nlinarith [(abs_le.mp (abs_log_one_add_sub_le hu)).1]
  · have h₁ : -Real.log (max (1 + u) d) ≤ -Real.log d :=
      neg_le_neg (Real.log_le_log hd (le_max_right _ _))
    nlinarith [(one_eighth_le_abs_cube hu).1, sq_nonneg (u - 1)]

/-- The same at any `r ≥ 2 d`. -/
theorem neg_log_add_le {d r : ℝ} (hd : 0 < d) (hr : 2 * d ≤ r) (s : ℝ) :
    -Real.log (max (r + s) d) ≤ -Real.log r + -1 / r * s + 1 / (2 * r ^ 2) * s ^ 2 +
      (12 - 8 * Real.log (d / r)) / r ^ 3 * |s| ^ 3 := by
  have hr₀ : 0 < r := by linarith
  have h₁ : max (r + s) d = r * max (1 + s / r) (d / r) := by
    rw [mul_max_of_nonneg _ _ hr₀.le, mul_add, mul_one, mul_div_cancel₀ _ hr₀.ne',
      mul_div_cancel₀ _ hr₀.ne']
  have hdr : 0 < d / r := by positivity
  have h₂ := neg_log_max_le hdr (by rw [div_le_iff₀ hr₀]; linarith) (s / r)
  rw [h₁, Real.log_mul hr₀.ne' (hdr.trans_le (le_max_right _ _)).ne', abs_div,
    abs_of_pos hr₀] at *
  refine (by linarith : _ ≤ -Real.log r + (-(s / r) + (s / r) ^ 2 / 2 +
    (12 - 8 * Real.log (d / r)) * (|s| / r) ^ 3)).trans (le_of_eq ?_)
  field_simp
  ring

/-- Taylor's theorem to second order, on either side of `r`: the error is at most `M |y - r| ^ 3` if
the third derivative is at most `M` between `r` and `y`. -/
theorem abs_sub_taylor_two_le {G G₁ G₂ G₃ : ℝ → ℝ} {M r y : ℝ}
    (h₁ : ∀ x ∈ uIcc r y, HasDerivAt G (G₁ x) x) (h₂ : ∀ x ∈ uIcc r y, HasDerivAt G₁ (G₂ x) x)
    (h₃ : ∀ x ∈ uIcc r y, HasDerivAt G₂ (G₃ x) x) (hM : ∀ x ∈ uIcc r y, |G₃ x| ≤ M) :
    |G y - (G r + G₁ r * (y - r) + G₂ r / 2 * (y - r) ^ 2)| ≤ M * |y - r| ^ 3 := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM r left_mem_uIcc)
  have hdist : ∀ x ∈ uIcc r y, |x - r| ≤ |y - r| := fun x hx ↦ abs_sub_left_of_mem_uIcc hx
  have hsub : ∀ x ∈ uIcc r y, uIcc r x ⊆ uIcc r y := fun x hx ↦ uIcc_subset_uIcc_left hx
  -- three times the mean value theorem
  have mvt : ∀ {g g' : ℝ → ℝ} {C : ℝ}, (∀ x ∈ uIcc r y, HasDerivAt g (g' x) x) →
      (∀ x ∈ uIcc r y, |g' x| ≤ C) → ∀ x ∈ uIcc r y, |g x - g r| ≤ C * |y - r| :=
    fun {g g' C} hg hC x hx ↦ by
      have h := (convex_uIcc r y).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hg z hz).hasDerivWithinAt) hC left_mem_uIcc hx
      have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC r left_mem_uIcc)
      exact h.trans (mul_le_mul_of_nonneg_left (hdist x hx) hC₀)
  have e₂ := mvt h₃ hM
  have e₁ := mvt (g := fun x ↦ G₁ x - G₂ r * (x - r)) (g' := fun x ↦ G₂ x - G₂ r)
    (fun x hx ↦ by
      simpa using (h₂ x hx).fun_sub (((hasDerivAt_id' x).sub_const r).const_mul (G₂ r))) e₂
  have e₀ := mvt (g := fun x ↦ G x - (G₁ r * (x - r) + G₂ r / 2 * (x - r) ^ 2))
    (g' := fun x ↦ G₁ x - (G₁ r + G₂ r * (x - r)))
    (fun x hx ↦ by
      have h := (hasDerivAt_id' x).sub_const r
      refine ((h₁ x hx).fun_sub ((h.const_mul (G₁ r)).fun_add
        ((h.fun_pow 2).const_mul (G₂ r / 2)))).congr_deriv ?_
      simp
      ring)
    (fun x hx ↦ by
      have h := e₁ x hx
      simp only [sub_self, mul_zero, sub_zero] at h
      rwa [← sub_sub, sub_right_comm]) y right_mem_uIcc
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero] at e₀
  calc _ = |G y - (G₁ r * (y - r) + G₂ r / 2 * (y - r) ^ 2) - G r| := by congr 1; ring
    _ ≤ _ := e₀
    _ = _ := by ring

/-- For a function held constant outside `[c', b']`, second-order Taylor polynomials at the points
of a smaller interval `[c, b]` are upper bounds up to a cubic error, for increments of any size. -/
theorem exists_clamp_add_le {G G₁ G₂ G₃ : ℝ → ℝ} {c' c b b' : ℝ} (hc : c' < c) (hb : b < b')
    (h₁ : ∀ x ∈ Icc c' b', HasDerivAt G (G₁ x) x) (h₂ : ∀ x ∈ Icc c' b', HasDerivAt G₁ (G₂ x) x)
    (h₃ : ∀ x ∈ Icc c' b', HasDerivAt G₂ (G₃ x) x) (hG₃ : ContinuousOn G₃ (Icc c' b')) :
    ∃ K, ∀ r ∈ Icc c b, |G₁ r| ≤ K ∧ |G₂ r / 2| ≤ K ∧ ∀ s, G (max c' (min (r + s) b')) ≤
      G r + G₁ r * s + G₂ r / 2 * s ^ 2 + K * |s| ^ 3 := by
  have bound : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc c' b') →
      ∃ M, 0 ≤ M ∧ ∀ x ∈ Icc c' b', |g x| ≤ M := fun hg ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      exact ⟨max 0 M, le_max_left _ _, fun x hx ↦ (hM x hx).trans (le_max_right _ _)⟩
  obtain ⟨M₀, hM₀, hG⟩ := bound fun x hx ↦ (h₁ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁, hG₁⟩ := bound fun x hx ↦ (h₂ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂, hG₂⟩ := bound fun x hx ↦ (h₃ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₃, hM₃, hG₃⟩ := bound hG₃
  obtain ⟨η, hη⟩ : ∃ η, η = min (c - c') (b' - b) := ⟨_, rfl⟩
  have hη₀ : 0 < η := hη ▸ lt_min (sub_pos.mpr hc) (sub_pos.mpr hb)
  have hηc : η ≤ c - c' := hη ▸ min_le_left _ _
  have hηb : η ≤ b' - b := hη ▸ min_le_right _ _
  refine ⟨M₁ + M₂ + M₃ + 2 * M₀ / η ^ 3 + M₁ / η ^ 2 + M₂ / η, fun r hr ↦ ?_⟩
  have hp₀ : 0 ≤ 2 * M₀ / η ^ 3 := by positivity
  have hp₁ : 0 ≤ M₁ / η ^ 2 := by positivity
  have hp₂ : 0 ≤ M₂ / η := by positivity
  have hr' : r ∈ Icc c' b' := ⟨hc.le.trans hr.1, hr.2.trans hb.le⟩
  have hr₁ := hG₁ r hr'
  have hr₂ : |G₂ r / 2| ≤ M₂ := by
    rw [abs_div, abs_two]
    linarith [hG₂ r hr', abs_nonneg (G₂ r)]
  refine ⟨by linarith, by linarith, fun s ↦ ?_⟩
  have hs₀ := abs_nonneg s
  rcases le_or_gt |s| η with hs | hs
  · -- a small increment stays in `[c', b']`
    have hs' := abs_le.mp hs
    have hrs : r + s ∈ Icc c' b' := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsub : uIcc r (r + s) ⊆ Icc c' b' := uIcc_subset_Icc hr' hrs
    have h := (abs_le.mp (abs_sub_taylor_two_le (fun x hx ↦ h₁ x (hsub hx))
      (fun x hx ↦ h₂ x (hsub hx)) (fun x hx ↦ h₃ x (hsub hx)) fun x hx ↦ hG₃ x (hsub hx))).2
    rw [add_sub_cancel_left] at h
    rw [min_eq_left hrs.2, max_eq_right hrs.1]
    nlinarith [pow_nonneg hs₀ 3]
  · -- for a large one, the cubic term is larger than all the others
    have e₀ : 2 * M₀ ≤ 2 * M₀ / η ^ 3 * |s| ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    have e₁ : M₁ * |s| ≤ M₁ / η ^ 2 * |s| ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc M₁ * |s| * η ^ 2 ≤ M₁ * |s| * |s| ^ 2 := by gcongr
        _ = _ := by ring
    have e₂ : M₂ * s ^ 2 ≤ M₂ / η * |s| ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη₀, ← sq_abs]
      calc M₂ * |s| ^ 2 * η ≤ M₂ * |s| ^ 2 * |s| := by gcongr
        _ = _ := by ring
    have f₀ := (abs_le.mp (hG (max c' (min (r + s) b')) ⟨le_max_left _ _,
      max_le (hr'.1.trans hr'.2) (min_le_right _ _)⟩)).2
    have f₁ := (abs_le.mp (hG r hr')).1
    have f₂ : -(M₁ * |s|) ≤ G₁ r * s := by
      have := (abs_le.mp (le_refl |G₁ r * s|)).1
      rw [abs_mul] at this
      nlinarith
    have f₃ : -(M₂ * s ^ 2) ≤ G₂ r / 2 * s ^ 2 := by nlinarith [(abs_le.mp hr₂).1, sq_nonneg s]
    have f₄ : 0 ≤ (M₁ + M₂ + M₃) * |s| ^ 3 := by positivity
    linarith

end TimeMonotoneODEs
