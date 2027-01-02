/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.FractionalDerivative
public import TimeMonotoneODEs.ForMathlib.IntegralL2
public import TimeMonotoneODEs.Appendices.RandomArrivals.RoughArrivals

/-!
# Arrivals on fractional derivatives and integrals of a Brownian path

* `selfSimilarGaussian_fracDeriv`: the fractional derivative of order `α < 1 / 2` of a Brownian path
  is a self-similar Gaussian path with exponent `1 / 2 - α`.
* `ae_exists_arrivesFromBelow_of_fracDeriv`: in the motivating example on such a path, solutions
  arrive in every interval of levels, for all parameters.
* `ae_forall_not_arrivesFromBelow_of_fracIntegral`: on a fractional integral of a Brownian path, of
  any order, solutions arrive at no level.

## References

* `maths/appendices/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {α : ℝ}

/-- The data for the integral in the fractional derivative of a Brownian path. -/
theorem brownian_frac_bounds (hB : IsBrownianReal B P) (hα : α < 1 / 2) (x : ℝ≥0) :
    let ν := volume.restrict (Ioc 0 (x : ℝ))
    let F := fun u ω ↦ (B x ω - B u.toNNReal ω) * ((x : ℝ) - u) ^ (-α - 1)
    let h := fun u : ℝ ↦ (((x : ℝ) - u) ^ (-α - 1 / 2)).toNNReal
    AEStronglyMeasurable (Function.uncurry F) (ν.prod P) ∧ Measurable h ∧ (∀ᵐ u ∂ν, h u ≠ 0) ∧
      ∫⁻ u, h u ∂ν ≠ ∞ ∧ ∀ᵐ u ∂ν, ∫⁻ ω, ‖F u ω‖ₑ ^ 2 ∂P ≤ (h u : ℝ≥0∞) ^ 2 := by
  intro ν F h
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hν : ∀ᵐ u : ℝ ∂ν, 0 < u ∧ u < x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (x : ℝ))] with u hu hux
    exact ⟨hu.1, hu.2.lt_of_ne hux⟩
  refine ⟨?_, by fun_prop, ?_, ?_, ?_⟩
  · refine AEStronglyMeasurable.mul
      (.sub ?_ (aestronglyMeasurable_uncurry hB.aemeasurable hB.cont _))
      (by fun_prop : Measurable fun p : ℝ × Ω ↦ ((x : ℝ) - p.1) ^ (-α - 1)).aestronglyMeasurable
    exact (hB.aemeasurable x).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  · filter_upwards [hν] with u hu
    exact (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)).ne'
  · have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le x.coe_nonneg).mp
      (intervalIntegrable_sub_rpow (r := -α - 1 / 2) (by linarith) 0 x x)
    exact (h₁.lintegral_lt_top).ne
  · filter_upwards [hν] with u hu
    have hs : 0 < (x : ℝ) - u := sub_pos.mpr hu.2
    have hlaw := hB.hasLaw_sub x u.toNNReal
    have hL := (hB.isGaussianProcess.hasGaussianLaw_sub (s := x) (t := u.toNNReal)).memLp_two
    have hmean : P[B x - B u.toNNReal] = 0 := by rw [hlaw.integral_eq, integral_id_gaussianReal]
    have hsq : ∫ ω, (B x ω - B u.toNNReal ω) ^ 2 ∂P = x - u := by
      have h₁ := variance_of_integral_eq_zero hL.aemeasurable hmean
      rw [hlaw.variance_eq, variance_id_gaussianReal, coe_nnDist, Real.dist_eq] at h₁
      rw [show (x : ℝ≥0).val - u.toNNReal.val = (x : ℝ) - u by
        rw [show u.toNNReal.val = u from Real.coe_toNNReal _ hu.1.le]; rfl, abs_of_pos hs] at h₁
      exact h₁.symm
    have hint : Integrable (fun ω ↦ (F u ω) ^ 2) P := by
      simp only [F, mul_pow]
      exact hL.integrable_sq.mul_const _
    have h₂ : ∀ ω, ‖F u ω‖ₑ ^ 2 = ENNReal.ofReal ((F u ω) ^ 2) := fun ω ↦ by
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    simp only [h₂]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ sq_nonneg _)]
    simp only [F, mul_pow]
    rw [integral_mul_const, hsq]
    have h₃ : ((h u : ℝ≥0) : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((((x : ℝ) - u) ^ (-α - 1 / 2)) ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity)]
      rfl
    rw [h₃]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le]
    nth_rewrite 1 [← Real.rpow_one ((x : ℝ) - u)]
    rw [← Real.rpow_add hs]
    congr 1
    push_cast
    ring

theorem memLp_two_fracDeriv (hB : IsBrownianReal B P) (hα : α < 1 / 2) (x : ℝ≥0) :
    MemLp (fun ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) x) 2 P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := brownian_frac_bounds hB hα x
  simp only [fracDeriv, intervalIntegral.integral_of_le x.coe_nonneg, Real.toNNReal_coe]
  exact (((hB.isGaussianProcess.hasGaussianLaw_eval x).memLp_two.const_mul _).add
    ((memLp_two_integral h₁ h₂ h₃ h₄ h₅).const_mul _)).const_mul _

/-- The mean of `Z` times the fractional derivative of the path is the fractional derivative of the
mean of `Z` times the path. -/
theorem integral_mul_fracDeriv (hB : IsBrownianReal B P) (hα : α < 1 / 2) (x : ℝ≥0) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) : ∫ ω, Z ω * fracDeriv α (fun u ↦ B u.toNNReal ω) x ∂P =
      fracDeriv α (fun u ↦ ∫ ω, Z ω * B u.toNNReal ω ∂P) x := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := brownian_frac_bounds hB hα x
  have hBL : ∀ y, Integrable (fun ω ↦ Z ω * B y ω) P := fun y ↦
    hZ.integrable_mul (hB.isGaussianProcess.hasGaussianLaw_eval y).memLp_two
  have hJ : Integrable (fun ω ↦ Z ω * ∫ u in Ioc 0 (x : ℝ),
      (B x ω - B u.toNNReal ω) * ((x : ℝ) - u) ^ (-α - 1)) P :=
    hZ.integrable_mul (memLp_two_integral h₁ h₂ h₃ h₄ h₅)
  have hswap := integral_mul_integral h₁ h₄ h₅ hZ
  simp only [fracDeriv, intervalIntegral.integral_of_le x.coe_nonneg, Real.toNNReal_coe]
  have h₆ : ∀ u : ℝ, ∫ ω, Z ω * ((B x ω - B u.toNNReal ω) * ((x : ℝ) - u) ^ (-α - 1)) ∂P =
      ((∫ ω, Z ω * B x ω ∂P) - ∫ ω, Z ω * B u.toNNReal ω ∂P) * ((x : ℝ) - u) ^ (-α - 1) :=
    fun u ↦ by
      rw [← integral_sub (hBL _) (hBL _), ← integral_mul_const]
      congr 1
      ext ω
      ring
  simp only [h₆] at hswap
  rw [← hswap]
  have h₇ : ∀ ω, Z ω * ((Real.Gamma (1 - α))⁻¹ * ((x : ℝ) ^ (-α) * B x ω + α *
      ∫ u in Ioc 0 (x : ℝ), (B x ω - B u.toNNReal ω) * ((x : ℝ) - u) ^ (-α - 1))) =
        (Real.Gamma (1 - α))⁻¹ * ((x : ℝ) ^ (-α) * (Z ω * B x ω) + α * (Z ω *
          ∫ u in Ioc 0 (x : ℝ), (B x ω - B u.toNNReal ω) * ((x : ℝ) - u) ^ (-α - 1))) :=
    fun ω ↦ by ring
  simp only [h₇]
  rw [integral_const_mul, integral_add ((hBL x).const_mul _) (hJ.const_mul _), integral_const_mul,
    integral_const_mul]

/-- Almost surely, a Brownian path is Hölder continuous on bounded intervals with every exponent
below `1 / 2`. -/
theorem ae_holder_brownian (hB : IsBrownianReal B P) {θ : ℝ} (hθ : θ ∈ Ioo 0 (1 / 2)) :
    ∀ᵐ ω ∂P, ∀ R : ℝ, ∃ C ≥ 0, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |B x.toNNReal ω - B y.toNNReal ω| ≤ C * |x - y| ^ θ := by
  have hinc : ∀ x y : ℝ≥0, ∃ v : ℝ≥0, (v : ℝ) ≤ 1 * |(x : ℝ) - y| ^ (2 * (1 / 2 : ℝ)) ∧
      HasLaw (fun ω ↦ B x ω - B y ω) (gaussianReal 0 v) P := fun x y ↦
    ⟨_, by rw [mul_one_div_cancel two_ne_zero, Real.rpow_one, one_mul]; exact le_rfl,
      hB.hasLaw_sub x y⟩
  filter_upwards [ae_holder_of_gaussian_increments hB.cont zero_le_one hinc hθ] with ω hω R
  obtain ⟨C, hC⟩ := hω R.toNNReal
  refine ⟨|C|, abs_nonneg C, fun x hx y hy ↦ ?_⟩
  have h := hC x.toNNReal (Real.toNNReal_le_toNNReal hx.2) y.toNNReal
    (Real.toNNReal_le_toNNReal hy.2)
  rw [Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

theorem integral_mul_brownian (hB : IsBrownianReal B P) (x y : ℝ≥0) :
    ∫ ω, B x ω * B y ω ∂P = min (x : ℝ) y := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h := hB.covariance_eval x y
  rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
    (hB.isGaussianProcess.hasGaussianLaw_eval y).memLp_two, hB.integral_eval, zero_mul,
    sub_zero] at h
  simpa using h

/-- The covariance of the fractional derivatives of a Brownian path at two levels. -/
theorem integral_fracDeriv_mul_fracDeriv (hB : IsBrownianReal B P) (hα : α < 1 / 2) (x y : ℝ≥0) :
    ∫ ω, fracDeriv α (fun u ↦ B u.toNNReal ω) x * fracDeriv α (fun u ↦ B u.toNNReal ω) y ∂P =
      fracDeriv α (fun v ↦ fracDeriv α (fun u ↦ min v u) x) y := by
  rw [integral_mul_fracDeriv hB hα y (memLp_two_fracDeriv hB hα x)]
  refine fracDeriv_congr y.coe_nonneg fun v hv ↦ ?_
  simp only [mul_comm _ (B v.toNNReal _)]
  rw [integral_mul_fracDeriv hB hα x (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two]
  refine fracDeriv_congr x.coe_nonneg fun u hu ↦ ?_
  rw [integral_mul_brownian hB, Real.coe_toNNReal _ hv.1, Real.coe_toNNReal _ hu.1]

theorem integral_fracDeriv_eq_zero (hB : IsBrownianReal B P) (hα : α < 1 / 2) (x : ℝ≥0) :
    ∫ ω, fracDeriv α (fun u ↦ B u.toNNReal ω) x ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h := integral_mul_fracDeriv hB hα x (memLp_const (1 : ℝ))
  simpa only [one_mul, hB.integral_eval, fracDeriv_zero] using h

theorem covariance_fracDeriv (hB : IsBrownianReal B P) (hα : α < 1 / 2) (x : ℝ≥0) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) : cov[fun ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) x, Z; P] =
      fracDeriv α (fun u ↦ ∫ ω, Z ω * B u.toNNReal ω ∂P) x := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [covariance_comm, covariance_eq_sub hZ (memLp_two_fracDeriv hB hα x),
    integral_fracDeriv_eq_zero hB hα, mul_zero, sub_zero, ← integral_mul_fracDeriv hB hα x hZ]
  rfl

/-- **The fractional derivative of a Brownian path**, of order `α < 1 / 2`, is a self-similar
Gaussian path with exponent `1 / 2 - α`. The noise at the scale `η` is the increment of the Brownian
path over the length `η` before `x`: it is independent of the path before. -/
theorem selfSimilarGaussian_fracDeriv (hB : IsBrownianReal B P) (hα₀ : 0 < α) (hα : α < 1 / 2) :
    SelfSimilarGaussian (fun x ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) x) (1 / 2 - α) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBL : ∀ y, MemLp (B y) 2 P := fun y ↦ (hB.isGaussianProcess.hasGaussianLaw_eval y).memLp_two
  have horth : ∀ (x : ℝ≥0) (Z : Ω → ℝ), MemLp Z 2 P → (∀ y, ∫ ω, Z ω * B y ω ∂P = 0) →
      ∫ ω, Z ω * fracDeriv α (fun u ↦ B u.toNNReal ω) x ∂P = 0 := fun x Z hZ h ↦ by
    rw [integral_mul_fracDeriv hB hα x hZ]
    simp only [h, fracDeriv_zero]
  refine ⟨isGaussianProcess_of_orthogonal hB.isGaussianProcess hB.integral_eval
    (memLp_two_fracDeriv hB hα) horth, integral_fracDeriv_eq_zero hB hα, fun l x y ↦ ?_,
    fun q hq ↦ ?_, ?_⟩
  · -- the scaling
    have hcov : ∀ x y : ℝ≥0, cov[fun ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) x,
        fun ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) y; P] =
          fracDeriv α (fun v ↦ fracDeriv α (fun u ↦ min v u) x) y := fun x y ↦ by
      rw [covariance_eq_sub (memLp_two_fracDeriv hB hα x) (memLp_two_fracDeriv hB hα y),
        integral_fracDeriv_eq_zero hB hα, zero_mul, sub_zero]
      exact integral_fracDeriv_mul_fracDeriv hB hα x y
    rw [hcov, hcov]
    rcases eq_or_ne l 0 with rfl | hl
    · rw [NNReal.coe_zero, Real.zero_rpow (by linarith), zero_mul, zero_mul, zero_mul,
        NNReal.coe_zero]
      simp [fracDeriv]
    have hl₀ : (0 : ℝ) < l := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hl)
    push_cast
    rw [fracDeriv_mul hl₀ y.coe_nonneg]
    have h₁ : ∀ v ∈ Icc (0 : ℝ) y, fracDeriv α (fun u ↦ min (l * v) u) (l * x) =
        l ^ (-α) * l * fracDeriv α (fun u ↦ min v u) x := fun v _ ↦ by
      rw [fracDeriv_mul hl₀ x.coe_nonneg, mul_assoc, ← fracDeriv_const_mul (l : ℝ)]
      exact congrArg (fun g ↦ (l : ℝ) ^ (-α) * fracDeriv α g x)
        (funext fun u ↦ (mul_min_of_nonneg v u hl₀.le).symm)
    rw [fracDeriv_congr y.coe_nonneg h₁, fracDeriv_const_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    nth_rewrite 3 [← Real.rpow_one (l : ℝ)]
    rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
    congr 1
    ring
  · -- the exponents
    have hθ : α + q ∈ Ioo 0 (1 / 2) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, ae_holder_brownian hB hθ]
      with ω hω hω₀ hhol R
    obtain ⟨C, hC₀, hC⟩ := hhol R
    obtain ⟨K, hK⟩ := abs_fracDeriv_sub_le (g := fun u ↦ B u.toNNReal ω) (α := α) (R := R)
      (hω.comp continuous_real_toNNReal).continuousOn (by simpa using hω₀) hθ.1.le
      (δ := q) (by ring) hq.1 (by linarith [hq.2]) hC₀ hC
    exact ⟨K, fun x hx y hy ↦ hK x ⟨x.coe_nonneg, hx⟩ y ⟨y.coe_nonneg, hy⟩⟩
  · -- the noise
    have hΓ : 0 < (Real.Gamma (1 - α))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
    refine ⟨_, hΓ, fun η x hη hηx ↦ ?_⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ≥0, (z : ℝ) = x - η := ⟨⟨x - η, by linarith⟩, rfl⟩
    have hsη : 0 < √η := Real.sqrt_pos.mpr hη
    have hUL : MemLp (fun ω ↦ (√η)⁻¹ * (B x - B z) ω) 2 P :=
      ((hBL x).sub (hBL z)).const_mul _
    refine ⟨fun ω ↦ (√η)⁻¹ * (B x - B z) ω, ?_, ?_, fun y hy ↦ ?_⟩
    · have h := gaussianReal_const_mul (hB.hasLaw_sub x z) (√η)⁻¹
      rw [mul_zero] at h
      convert h using 2
      refine NNReal.eq ?_
      change (1 : ℝ) = (√η)⁻¹ ^ 2 * |(x : ℝ) - z|
      rw [hz, sub_sub_cancel, abs_of_pos hη, inv_pow, Real.sq_sqrt hη.le, inv_mul_cancel₀ hη.ne']
    · refine isGaussianProcess_of_orthogonal hB.isGaussianProcess hB.integral_eval (fun i ↦ ?_)
        fun i Z hZ h ↦ ?_
      · rcases i with i | y
        exacts [hUL, memLp_two_fracDeriv hB hα y]
      · rcases i with i | y
        · have h₁ : ∀ ω, Z ω * ((√η)⁻¹ * (B x - B z) ω) =
              (√η)⁻¹ * (Z ω * B x ω - Z ω * B z ω) := fun ω ↦ by simp only [Pi.sub_apply]; ring
          simp only [Sum.elim_inl, h₁]
          have h₂ : ∀ a, Integrable (fun ω ↦ Z ω * B a ω) P := fun a ↦ hZ.integrable_mul (hBL a)
          rw [integral_const_mul, integral_sub (h₂ x) (h₂ z), h, h, sub_zero, mul_zero]
        · exact horth y Z hZ h
    · -- the mean of the noise times the Brownian path
      obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ u : ℝ, g u = (√η)⁻¹ * max (u - (z : ℝ)) 0 :=
        ⟨_, fun _ ↦ rfl⟩
      have hgu : ∀ u ∈ Icc (0 : ℝ) x,
          ∫ ω, (√η)⁻¹ * (B x - B z) ω * B u.toNNReal ω ∂P = g u := fun u hu ↦ by
        have h₁ : ∀ ω, (√η)⁻¹ * (B x - B z) ω * B u.toNNReal ω =
            (√η)⁻¹ * (B x ω * B u.toNNReal ω - B z ω * B u.toNNReal ω) := fun ω ↦ by
          simp only [Pi.sub_apply]; ring
        simp only [h₁]
        have h₂ : ∀ a, Integrable (fun ω ↦ B a ω * B u.toNNReal ω) P :=
          fun a ↦ (hBL a).integrable_mul (hBL _)
        rw [integral_const_mul, integral_sub (h₂ x) (h₂ z), integral_mul_brownian hB,
          integral_mul_brownian hB, Real.coe_toNNReal _ hu.1, min_eq_right hu.2, hg]
        rcases le_total u z with h₂ | h₂
        · rw [min_eq_right h₂, max_eq_right (by linarith), sub_self]
        · rw [min_eq_left h₂, max_eq_left (by linarith)]
      have hyz : (y : ℝ) ≤ z := by rw [hz]; linarith
      have hzx : (z : ℝ) < x := by rw [hz]; linarith
      have hyx : (y : ℝ) ≤ x := hyz.trans hzx.le
      have hcy : cov[fun ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) y,
          fun ω ↦ (√η)⁻¹ * (B x - B z) ω; P] = 0 := by
        rw [covariance_fracDeriv hB hα y hUL,
          fracDeriv_congr (g' := fun _ ↦ 0) y.coe_nonneg fun u hu ↦ ?_, fracDeriv_zero]
        rw [hgu u ⟨hu.1, hu.2.trans hyx⟩, hg, max_eq_right (by linarith [hu.2]), mul_zero]
      have hcx : cov[fun ω ↦ fracDeriv α (fun u ↦ B u.toNNReal ω) x,
          fun ω ↦ (√η)⁻¹ * (B x - B z) ω; P] = fracDeriv α g x := by
        rw [covariance_fracDeriv hB hα x hUL]
        exact fracDeriv_congr x.coe_nonneg hgu
      have hgx : g x = √η := by
        rw [hg, hz, sub_sub_cancel, max_eq_left hη.le, inv_mul_eq_div, Real.div_sqrt]
      have hglip : ∀ a ∈ Icc (0 : ℝ) x, ∀ b ∈ Icc (0 : ℝ) x,
          |g a - g b| ≤ (√η)⁻¹ * |a - b| ^ (1 : ℝ) := fun a _ b _ ↦ by
        rw [hg, hg, Real.rpow_one, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hsη)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hsη).le
        refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
        congr 1
        ring
      have hint := intervalIntegrable_fracDeriv (α := α) (θ := 1) (δ := 1 - α) (R := (x : ℝ))
        (g := g) (by rw [funext hg]; fun_prop) rfl (by linarith) hglip le_rfl x.coe_nonneg le_rfl
      -- the part of the integral up to `z`
      have hle : √η * ∫ u in (0 : ℝ)..z, ((x : ℝ) - u) ^ (-α - 1) ≤
          ∫ u in (0 : ℝ)..x, (g x - g u) * ((x : ℝ) - u) ^ (-α - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        have h₁ : ∫ u in (0 : ℝ)..z, √η * ((x : ℝ) - u) ^ (-α - 1) =
            ∫ u in (0 : ℝ)..z, (g x - g u) * ((x : ℝ) - u) ^ (-α - 1) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le z.coe_nonneg] at hu
          have h₂ : g u = 0 := by
            rw [hg, max_eq_right (by linarith [hu.2]), mul_zero]
          simp only [hgx, h₂, sub_zero]
        rw [h₁]
        refine intervalIntegral.integral_mono_interval le_rfl z.coe_nonneg hzx.le ?_ hint
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦ ?_)
        have h₂ : g u ≤ g x := by
          rw [hg, hg]
          gcongr
          exact hu.2
        exact mul_nonneg (sub_nonneg.mpr h₂) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
      have hker := mul_integral_sub_rpow (α := α) z.coe_nonneg hzx
      rw [covariance_sub_left (memLp_two_fracDeriv hB hα x) (memLp_two_fracDeriv hB hα y) hUL, hcx,
        hcy, sub_zero, fracDeriv, hgx]
      gcongr
      calc η ^ (1 / 2 - α) = √η * η ^ (-α) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη]
            congr 1
        _ = (x : ℝ) ^ (-α) * √η + α * (√η * ∫ u in (0 : ℝ)..z, ((x : ℝ) - u) ^ (-α - 1)) := by
            have h₁ : (x : ℝ) - z = η := by rw [hz, sub_sub_cancel]
            rw [h₁] at hker
            linear_combination (-√η) * hker
        _ ≤ _ := by
            have h₁ := mul_le_mul_of_nonneg_left hle hα₀.le
            rw [hgx] at h₁
            linarith

/-- For almost every Brownian path, the fractional derivative of order `α < 1 / 2` is at every level
`x > 0` the derivative of the fractional integral of order `1 - α`. -/
theorem ae_hasDerivAt_fracIntegral (hB : IsBrownianReal B P) (hα₀ : 0 < α) (hα : α < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ x > 0, HasDerivAt (fracIntegral (1 - α) fun u ↦ B u.toNNReal ω)
      (fracDeriv α (fun u ↦ B u.toNNReal ω) x) x := by
  obtain ⟨θ, hθ₁, hθ₂⟩ := exists_between hα
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, ae_holder_brownian hB ⟨hα₀.trans hθ₁, hθ₂⟩]
    with ω hω hω₀ hhol x hx
  obtain ⟨C, hC₀, hC⟩ := hhol (x + 1)
  exact hasDerivAt_fracIntegral (hω.comp continuous_real_toNNReal).continuousOn (by simpa using hω₀)
    hα₀ hθ₁ (by linarith) hC₀ hC ⟨hx, lt_add_one x⟩

/-- **Rougher paths.** On the fractional derivative of order `α` of a Brownian path, with
`0 < α < 1 / 2`, almost surely, in every interval of levels there is one at which a solution arrives
on the zero path from below, for all parameters. -/
theorem ae_exists_arrivesFromBelow_of_fracDeriv (hB : IsBrownianReal B P) (hα₀ : 0 < α)
    (hα : α < 1 / 2) : ∀ᵐ ω ∂P, ∀ v κ θ σ : ℝ, 0 < κ → 0 < θ → 0 < σ →
      ∀ x x' : ℝ, 0 ≤ x → x < x' → ∃ ξ ∈ Ioo x x', ∃ τ,
        v + κ * (θ * τ - ξ) + σ * fracDeriv α (fun u ↦ B u.toNNReal ω) ξ.toNNReal = 0 ∧
          ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) +
            σ * fracDeriv α (fun u ↦ B u.toNNReal ω) x.toNNReal) τ ξ :=
  (selfSimilarGaussian_fracDeriv hB hα₀ hα).ae_exists_arrivesFromBelow (by linarith) (by linarith)

/-- At a given level `ξ > 0`, almost surely no solution arrives. -/
theorem ae_not_arrivesFromBelow_of_fracDeriv (hB : IsBrownianReal B P) (hα₀ : 0 < α)
    (hα : α < 1 / 2) {v κ θ σ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, ∀ τ, v + κ * (θ * τ - ξ) + σ * fracDeriv α (fun u ↦ B u.toNNReal ω) ξ.toNNReal = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) +
        σ * fracDeriv α (fun u ↦ B u.toNNReal ω) x.toNNReal) τ ξ :=
  (selfSimilarGaussian_fracDeriv hB hα₀ hα).ae_not_arrivesFromBelow (by linarith) (by linarith)
    hκ hθ hσ hξ

/-- A fractional integral of any order `β > 0` of a Brownian path is Hölder continuous on bounded
intervals with an exponent above `1 / 2`. -/
theorem ae_holder_fracIntegral (hB : IsBrownianReal B P) {β : ℝ} (hβ : 0 < β) :
    ∃ q > (1 / 2 : ℝ), ∀ᵐ ω ∂P, ∀ R : ℝ≥0, ∃ C : ℝ, ∀ x ≤ R, ∀ y ≤ R,
      |fracIntegral β (fun u ↦ B u.toNNReal ω) x - fracIntegral β (fun u ↦ B u.toNNReal ω) y| ≤
        C * |(x : ℝ) - y| ^ q := by
  rcases le_or_gt 1 β with hβ₁ | hβ₁
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [hB.cont] with ω hω R
    have hg : Continuous fun u : ℝ ↦ B u.toNNReal ω := hω.comp continuous_real_toNNReal
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc 0 (R : ℝ)))
    obtain ⟨K, hK⟩ := abs_fracIntegral_sub_le hβ₁ hg.continuousOn hC
    exact ⟨K, fun x hx y hy ↦ by
      rw [Real.rpow_one]; exact hK x ⟨x.coe_nonneg, hx⟩ y ⟨y.coe_nonneg, hy⟩⟩
  obtain ⟨θ, hθ₁, hθ₂⟩ := exists_between (show max 0 (1 / 2 - β) < min (1 / 2) (1 - β) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩)
  rw [max_lt_iff] at hθ₁
  rw [lt_min_iff] at hθ₂
  refine ⟨θ + β, by linarith [hθ₁.2], ?_⟩
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, ae_holder_brownian hB ⟨hθ₁.1, hθ₂.1⟩]
    with ω hω hω₀ hhol R
  have hg : Continuous fun u : ℝ ↦ B u.toNNReal ω := hω.comp continuous_real_toNNReal
  obtain ⟨C, hC₀, hC⟩ := hhol R
  obtain ⟨K, hK⟩ := abs_fracDeriv_sub_le (g := fun u ↦ B u.toNNReal ω) (α := -β) (R := R)
    hg.continuousOn (by simpa using hω₀) hθ₁.1.le (δ := θ + β) (by ring)
    (by linarith [hθ₁.1]) (by linarith [hθ₂.2]) hC₀ hC
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  rw [fracIntegral_eq_fracDeriv hβ x.coe_nonneg hg.continuousOn,
    fracIntegral_eq_fracDeriv hβ y.coe_nonneg hg.continuousOn]
  exact hK x ⟨x.coe_nonneg, hx⟩ y ⟨y.coe_nonneg, hy⟩

/-- On a fractional integral of a Brownian path, of any order, almost surely no solution arrives at
any level `ξ > 0`, for all parameters. -/
theorem ae_forall_not_arrivesFromBelow_of_fracIntegral (hB : IsBrownianReal B P) {β : ℝ}
    (hβ : 0 < β) : ∀ᵐ ω ∂P, ∀ v κ θ σ : ℝ, 0 < κ → 0 < θ → 0 < σ → ∀ ξ > 0, ∀ τ,
      v + κ * (θ * τ - ξ) + σ * fracIntegral β (fun u ↦ B u.toNNReal ω) ξ.toNNReal = 0 →
        ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) +
          σ * fracIntegral β (fun u ↦ B u.toNNReal ω) x.toNNReal) τ ξ := by
  obtain ⟨q, hq, h⟩ := ae_holder_fracIntegral hB hβ
  filter_upwards [h] with ω hω v κ θ σ hκ hθ hσ ξ hξ τ hτ
  exact not_arrivesFromBelow_of_forall_abs_sub_le
    (w := fun x : ℝ≥0 ↦ fracIntegral β (fun u ↦ B u.toNNReal ω) x) hq hω hκ hθ hσ hξ hτ

end TimeMonotoneODEs
