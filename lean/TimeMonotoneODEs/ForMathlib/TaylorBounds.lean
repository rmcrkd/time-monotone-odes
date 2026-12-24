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
a cubic error, for increments of any size. They are used for the mean after a Gaussian step
(`GaussianStep.lean`), and are not specific to this work.
-/

@[expose] public section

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

end TimeMonotoneODEs
