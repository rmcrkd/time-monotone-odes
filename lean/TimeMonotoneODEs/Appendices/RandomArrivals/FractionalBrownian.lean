/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.RandomArrivals.RoughArrivals

/-!
# Arrivals on fractional Brownian paths

* `IsFractionalBrownian`: a fractional Brownian motion with Hurst parameter `H`. Mathlib has neither
  a definition nor a construction.
* `IsFractionalBrownian.selfSimilarGaussian`: it is a self-similar Gaussian path.
* `IsFractionalBrownian.ae_exists_arrivesFromBelow`,
  `IsFractionalBrownian.ae_forall_not_arrivesFromBelow`: in the motivating example, solutions arrive
  in every interval of levels if `H < 1 / 2`, and at no level if `H > 1 / 2`.

## References

* `maths/appendices/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {H : ℝ}

/-- A fractional Brownian motion with Hurst parameter `H`, on the levels `x ≥ 0`: a centred Gaussian
process with almost surely continuous paths and the covariance
`(x ^ (2 H) + y ^ (2 H) - |x - y| ^ (2 H)) / 2`. -/
structure IsFractionalBrownian (W : ℝ≥0 → Ω → ℝ) (H : ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess W P
  integral_eq_zero : ∀ x, P[W x] = 0
  covariance_eq : ∀ x y : ℝ≥0, cov[W x, W y; P] =
    ((x : ℝ) ^ (2 * H) + (y : ℝ) ^ (2 * H) - |(x : ℝ) - y| ^ (2 * H)) / 2
  cont : ∀ᵐ ω ∂P, Continuous (W · ω)

namespace IsFractionalBrownian

theorem memLp_two (hW : IsFractionalBrownian W H P) (x : ℝ≥0) : MemLp (W x) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval x).memLp_two

theorem covariance_sub_sub (hW : IsFractionalBrownian W H P) (x y z t : ℝ≥0) :
    cov[W x - W y, W z - W t; P] = (|(x : ℝ) - t| ^ (2 * H) + |(y : ℝ) - z| ^ (2 * H) -
      |(x : ℝ) - z| ^ (2 * H) - |(y : ℝ) - t| ^ (2 * H)) / 2 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := hW.memLp_two
  rw [covariance_sub_left (h x) (h y) ((h z).sub (h t)), covariance_sub_right (h x) (h z) (h t),
    covariance_sub_right (h y) (h z) (h t)]
  simp only [hW.covariance_eq]
  ring

/-- The increment from `y` to `x` is Gaussian with the variance `|x - y| ^ (2 H)`. -/
theorem hasLaw_sub (hW : IsFractionalBrownian W H P) (hH : 0 < H) (x y : ℝ≥0) :
    HasLaw (W x - W y) (gaussianReal 0 (|(x : ℝ) - y| ^ (2 * H)).toNNReal) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := hW.memLp_two
  have hG : HasGaussianLaw (W x - W y) P := hW.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hG.aemeasurable, ?_⟩
  have hvar : Var[W x - W y; P] = |(x : ℝ) - y| ^ (2 * H) := by
    rw [← covariance_self hG.aemeasurable, hW.covariance_sub_sub, abs_sub_comm (y : ℝ) x, sub_self,
      sub_self, abs_zero, Real.zero_rpow (by positivity)]
    ring
  have hmean : P[W x - W y] = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub ((h x).integrable one_le_two) ((h y).integrable one_le_two),
      hW.integral_eq_zero, hW.integral_eq_zero, sub_zero]
  rw [hG.map_eq_gaussianReal, hmean, hvar]

/-- A fractional Brownian motion is a self-similar Gaussian path. The noise at the scale `η` is its
increment over the length `η` before `x`. -/
theorem selfSimilarGaussian (hW : IsFractionalBrownian W H P) (hH : 0 < H) :
    SelfSimilarGaussian W H P where
  isGaussianProcess := hW.isGaussianProcess
  integral_eq_zero := hW.integral_eq_zero
  covariance_mul l x y := by
    rw [hW.covariance_eq, hW.covariance_eq]
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg l.coe_nonneg, Real.mul_rpow l.coe_nonneg x.coe_nonneg,
      Real.mul_rpow l.coe_nonneg y.coe_nonneg, Real.mul_rpow l.coe_nonneg (abs_nonneg _)]
    ring
  holder q hq := ae_holder_of_gaussian_increments hW.cont zero_le_one (fun x y ↦
    ⟨_, by rw [Real.coe_toNNReal _ (by positivity), one_mul], hW.hasLaw_sub hH x y⟩) hq
  noise := by
    refine ⟨1 / 2, by norm_num, fun η x hη hηx ↦ ?_⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ≥0, (z : ℝ) = x - η := ⟨⟨x - η, by linarith⟩, rfl⟩
    have hηH : 0 < η ^ H := by positivity
    have hsq : (η ^ H) ^ 2 = η ^ (2 * H) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, mul_comm]
      rfl
    refine ⟨fun ω ↦ (η ^ H)⁻¹ * (W x - W z) ω, ?_, ?_, fun y hy ↦ ?_⟩
    · have h := gaussianReal_const_mul (hW.hasLaw_sub hH x z) (η ^ H)⁻¹
      rw [mul_zero, hz, sub_sub_cancel, abs_of_pos hη] at h
      convert h using 2
      refine NNReal.eq ?_
      push_cast
      rw [Real.coe_toNNReal _ (by positivity), ← hsq]
      field_simp
    · classical
      refine hW.isGaussianProcess.of_isGaussianProcess fun i ↦ ?_
      rcases i with i | y
      · exact ⟨{x, z}, (η ^ H)⁻¹ • (ContinuousLinearMap.proj ⟨x, by simp⟩ -
          ContinuousLinearMap.proj ⟨z, by simp⟩), fun ω ↦ by simp⟩
      · exact ⟨{y}, ContinuousLinearMap.proj ⟨y, by simp⟩, fun ω ↦ by simp⟩
    · rw [covariance_const_mul_right, hW.covariance_sub_sub, hz]
      have h₁ : |(x : ℝ) - (x - η)| = η := by rw [sub_sub_cancel, abs_of_pos hη]
      have h₂ : |(y : ℝ) - (x - η)| ^ (2 * H) ≤ |(y : ℝ) - x| ^ (2 * H) := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      rw [h₁, sub_self, abs_zero, Real.zero_rpow (by positivity)]
      calc 1 / 2 * η ^ H = (η ^ H)⁻¹ * (η ^ (2 * H) / 2) := by rw [← hsq]; field_simp
        _ ≤ _ := by gcongr; linarith

/-- **Rougher paths.** On a fractional Brownian path with `H < 1 / 2`, almost surely, in every
interval of levels there is one at which a solution arrives on the zero path from below, for all
parameters. -/
theorem ae_exists_arrivesFromBelow (hW : IsFractionalBrownian W H P) (hH : 0 < H)
    (hH₂ : H < 1 / 2) : ∀ᵐ ω ∂P, ∀ v κ θ σ : ℝ, 0 < κ → 0 < θ → 0 < σ →
      ∀ x x' : ℝ, 0 ≤ x → x < x' → ∃ ξ ∈ Ioo x x', ∃ τ,
        v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 ∧
          ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ :=
  (hW.selfSimilarGaussian hH).ae_exists_arrivesFromBelow hH hH₂

/-- **Smoother paths.** On a fractional Brownian path with `H > 1 / 2`, almost surely no solution
arrives at any level `ξ > 0`, for all parameters. -/
theorem ae_forall_not_arrivesFromBelow (hW : IsFractionalBrownian W H P) (hH : 1 / 2 < H) :
    ∀ᵐ ω ∂P, ∀ v κ θ σ : ℝ, 0 < κ → 0 < θ → 0 < σ → ∀ ξ > 0, ∀ τ,
      v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 →
        ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ :=
  (hW.selfSimilarGaussian (by linarith)).ae_forall_not_arrivesFromBelow hH

/-- At a given level `ξ > 0`, almost surely no solution arrives. -/
theorem ae_not_arrivesFromBelow (hW : IsFractionalBrownian W H P) (hH : 0 < H) (hH₁ : H < 1)
    {v κ θ σ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, ∀ τ, v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ :=
  (hW.selfSimilarGaussian hH).ae_not_arrivesFromBelow hH hH₁ hκ hθ hσ hξ

end IsFractionalBrownian

end TimeMonotoneODEs
