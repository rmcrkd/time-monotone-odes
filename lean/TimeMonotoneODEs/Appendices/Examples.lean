/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.SolutionSpace

/-!
# Examples for Result 1

## Main statements

* `not_uniqueFrom_of_not_monotone`: Result 1 needs (N). A positive continuous field that is not
  monotone in time can have two solutions from one start.
* `not_uniqueFrom_pathField`: in the motivating example with zero initial variance, some path `w`
  gives two solutions, and one of them falls below the start.
* `exists_isSolution_constant`: a path that rises, is constant for some time and rises again is the
  only solution of an equation with a simple field, whose zero path has a jump.

## References

* `maths/appendices/d-examples.md`
* `maths/4-fast-reversion.md`, a start with zero variance
* `maths/appendices/g-solution-space.md`
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

/-- Without (N): the field `1 + √|x - t|` is continuous and positive, so (Z) holds, but
`t` and `t + t ^ 2 / 4` both solve the equation from `(0, 0)`. -/
theorem not_uniqueFrom_of_not_monotone : ∃ f : ℝ → ℝ → ℝ, Continuous (uncurry f) ∧
    (∀ t x, 0 < f t x) ∧ ZeroPathEqEssLimsup f ∧
      ¬ UniqueFrom f 0 0 := by
  have hpos : ∀ t x : ℝ, 0 < 1 + √|x - t| := fun t x ↦ by positivity
  refine ⟨fun t x ↦ 1 + √|x - t|, by unfold uncurry; fun_prop, hpos, fun x ↦ ?_, fun h ↦ ?_⟩
  · -- the zero path is `-∞` at every level
    have : zeroPath (fun t x ↦ 1 + √|x - t|) = fun _ ↦ ⊥ := by
      ext x
      simp [zeroPath, (hpos _ x).not_ge]
    rw [this]
    exact limsup_const_bot.symm
  have h₁ : IsSolution (fun t x ↦ 1 + √|x - t|) 0 0 2 fun t ↦ t :=
    ⟨rfl, fun t _ ↦ by simpa using! hasDerivWithinAt_id t _⟩
  have h₂ : IsSolution (fun t x ↦ 1 + √|x - t|) 0 0 2 fun t ↦ t + t ^ 2 / 4 := by
    refine ⟨by simp, fun t ht ↦ ?_⟩
    have hroot : √|t + t ^ 2 / 4 - t| = t / 2 := by
      rw [show t + t ^ 2 / 4 - t = (t / 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
        Real.sqrt_sq (by linarith [ht.1])]
    have hd := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 4)
    simp only [hroot]
    convert! hd.hasDerivWithinAt using 1
    simp only [id]
    ring
  have := h h₁ h₂ (show (1 : ℝ) ∈ Ico 0 (min 2 2) by norm_num)
  norm_num at this

/-- The motivating example with zero initial variance: for some continuous path `w`, both
`κ θ t² / 2` and `-κ θ t²` are solutions from `(0, 0)`. The second one falls, with a negative
variance. -/
theorem not_uniqueFrom_pathField {κ θ σ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ w 0 = 0 ∧
      ¬ UniqueFrom (fun t x ↦ κ * (θ * t - x) + σ * w x) 0 0 := by
  have hκθ := mul_pos hκ hθ
  refine ⟨fun x ↦ (κ * x - 3 * √(-(κ * θ * x))) / σ, by fun_prop, by simp, fun h ↦ ?_⟩
  have hf : (fun t x ↦ κ * (θ * t - x) + σ * ((κ * x - 3 * √(-(κ * θ * x))) / σ)) =
      fun t x ↦ κ * θ * t - 3 * √(-(κ * θ * x)) := by
    ext t x
    field_simp
    ring
  rw [hf] at h
  have h₁ : IsSolution (fun t x ↦ κ * θ * t - 3 * √(-(κ * θ * x))) 0 0 2
      fun t ↦ κ * θ / 2 * t ^ 2 := by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    have hroot : √(-(κ * θ * (κ * θ / 2 * t ^ 2))) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (by positivity))
    have hd := ((hasDerivAt_pow 2 t).const_mul (κ * θ / 2)).hasDerivWithinAt (s := Ico 0 2)
    simp only [hroot]
    convert! hd using 1
    norm_num
    ring
  have h₂ : IsSolution (fun t x ↦ κ * θ * t - 3 * √(-(κ * θ * x))) 0 0 2
      fun t ↦ -(κ * θ) * t ^ 2 := by
    refine ⟨by simp, fun t ht ↦ ?_⟩
    have hroot : √(-(κ * θ * (-(κ * θ) * t ^ 2))) = κ * θ * t := by
      rw [show -(κ * θ * (-(κ * θ) * t ^ 2)) = (κ * θ * t) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hκθ.le ht.1)]
    have hd := ((hasDerivAt_pow 2 t).const_mul (-(κ * θ))).hasDerivWithinAt (s := Ico 0 2)
    simp only [hroot]
    convert! hd using 1
    norm_num
    ring
  have := h h₁ h₂ (show (1 : ℝ) ∈ Ico 0 (min 2 2) by norm_num)
  norm_num at this
  linarith

/-- A path that is constant for some time: `1 - (1 - t)²` until `t = 1`, then `1` until `t = 2`,
then `1 + (t - 2)²`. It is the only solution from `(0, 0)` for the field `2 max (√(1 - x), t - 2)`,
where the root is `0` for `x ≥ 1`. The zero path has a jump at the level `1`. -/
theorem exists_isSolution_constant : ∃ f : ℝ → ℝ → ℝ, f = (fun t x ↦ 2 * max √(1 - x) (t - 2)) ∧
    TimeMonotone f ∧ (∀ t, Antitone (f t)) ∧ (∀ x, zeroPath f x = if x < 1 then ⊥ else 2) ∧
    (∀ T, IsSolution f 0 0 T fun t ↦ 1 - max (1 - t) 0 ^ 2 + max (t - 2) 0 ^ 2) ∧
    UniqueFrom f 0 0 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ 2 * max √(1 - x) (t - 2) := ⟨_, rfl⟩
  have hfa (t : ℝ) : Antitone (f t) := fun x y h ↦ by
    simp only [hf]
    gcongr
  refine ⟨f, hf, ⟨?_, fun s t h x ↦ ?_⟩, hfa, fun x ↦ ?_, fun T ↦ ⟨by norm_num, fun t _ ↦ ?_⟩,
    uniqueFrom_of_antitone hfa 0 0⟩
  · simp only [hf, uncurry_def]
    fun_prop
  · simp only [hf]
    gcongr
  · split_ifs with hx
    · have h (t : ℝ) : 0 < f t x := by
        have := Real.sqrt_pos.mpr (sub_pos.mpr hx)
        simp [hf, this]
      simp [zeroPath, (h _).not_ge]
    · have h (t : ℝ) : f t x ≤ 0 ↔ t ≤ 2 := by
        simp only [hf, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hx))]
        exact ⟨fun h ↦ by linarith [le_max_right 0 (t - 2)], fun h ↦ by
          rw [max_eq_left (by linarith), mul_zero]⟩
      simp only [zeroPath, h]
      exact le_antisymm (iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr ht)
        (le_iSup₂ (f := fun (t : ℝ) (_ : t ≤ 2) ↦ (t : EReal)) 2 le_rfl)
  · -- the square of the positive part is differentiable
    have hsq (u : ℝ) : HasDerivAt (fun u ↦ max u 0 ^ 2) (2 * max u 0) u := by
      rcases lt_trichotomy u 0 with hu | rfl | hu
      · rw [max_eq_right hu.le, mul_zero]
        refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hu] with v hv
        simp [max_eq_right hv.le]
      · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
        refine (Asymptotics.isBigO_of_le _ fun v ↦ ?_).trans_isLittleO
          (Asymptotics.isLittleO_pow_id one_lt_two)
        have := pow_le_pow_left₀ (le_max_right v 0) (max_le (le_abs_self v) (abs_nonneg v)) 2
        simpa [abs_of_nonneg (sq_nonneg (max v 0))] using this
      · rw [max_eq_left hu.le]
        have h := (hasDerivAt_id u).pow 2
        refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hu] with v hv
        simp [max_eq_left hv.le]
    have hd := ((((hsq (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).const_sub 1).add
      ((hsq (t - 2)).comp t ((hasDerivAt_id t).sub_const 2))).hasDerivWithinAt (s := Ico 0 T)
    refine hd.congr_deriv ?_
    simp only [hf]
    rcases le_total t 1 with h₁ | h₁
    · rw [max_eq_left (sub_nonneg.mpr h₁), max_eq_right (by linarith : t - 2 ≤ 0)]
      rw [show 1 - (1 - (1 - t) ^ 2 + 0 ^ 2) = (1 - t) ^ 2 by ring, Real.sqrt_sq (by linarith),
        max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h₁), Real.sqrt_eq_zero_of_nonpos
        (by nlinarith [sq_nonneg (max (t - 2) 0)]), max_comm 0]
      ring

end TimeMonotoneODEs
