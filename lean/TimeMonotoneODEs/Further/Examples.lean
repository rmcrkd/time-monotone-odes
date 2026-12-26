/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# Examples for Result 1

## Main statements

* `not_uniqueFrom_of_not_monotone`: Result 1 needs (N). A positive continuous field that is not
  monotone in time can have two solutions from one start.
* `not_uniqueFrom_pathField`: in the motivating example with zero initial variance, some path `w`
  gives two solutions, and one of them falls below the start.

## References

* `maths/d-examples.md`
* `maths/4-motivating-example.md`, a start with zero variance
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

/-- Without (N): the field `1 + √|x - t|` is continuous and positive, so (Z) holds, but
`t` and `t + t ^ 2 / 4` both solve the equation from `(0, 0)`. -/
theorem not_uniqueFrom_of_not_monotone : ∃ f : ℝ → ℝ → ℝ, Continuous (uncurry f) ∧
    (∀ t x, 0 < f t x) ∧ (∀ x, zeroPath f x = essLimsup (zeroPath f) x) ∧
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

end TimeMonotoneODEs
