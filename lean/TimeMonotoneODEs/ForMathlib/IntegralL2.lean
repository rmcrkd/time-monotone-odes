/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.HolderPath

/-!
# Integrals of random variables in `L²`

* `memLp_two_integral`: an integral of random variables is in `L²` if their `L²` norms are
  integrable (a case of Minkowski's inequality for integrals).
* `integral_mul_integral`: the mean of a product with such an integral.
* `aestronglyMeasurable_uncurry`: a process with almost surely continuous paths is jointly
  measurable.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The inequality of Cauchy and Schwarz, squared. -/
theorem lintegral_mul_sq_le {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} {f g : ι → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ u, f u * g u ∂ν) ^ 2 ≤ (∫⁻ u, f u ^ 2 ∂ν) * ∫⁻ u, g u ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simp only [ENNReal.rpow_two, Pi.mul_apply] at h
  calc _ ≤ ((∫⁻ u, f u ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ u, g u ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, rpow_half_sq, rpow_half_sq]

section integral

variable {ν : Measure ℝ} [SFinite ν] [IsProbabilityMeasure P] {F : ℝ → Ω → ℝ} {h : ℝ → ℝ≥0}

/-- An integral of random variables `F u` with `L²` norms of at most `h u` is in `L²`, if `h` is
integrable (Minkowski's inequality). -/
theorem memLp_two_integral (hF : AEStronglyMeasurable (Function.uncurry F) (ν.prod P))
    (hh : Measurable h) (hh₀ : ∀ᵐ u ∂ν, h u ≠ 0) (hhi : ∫⁻ u, h u ∂ν ≠ ∞)
    (hFh : ∀ᵐ u ∂ν, ∫⁻ ω, ‖F u ω‖ₑ ^ 2 ∂P ≤ (h u : ℝ≥0∞) ^ 2) :
    MemLp (fun ω ↦ ∫ u, F u ω ∂ν) 2 P := by
  have hhe : Measurable fun u ↦ (h u : ℝ≥0∞) := hh.coe_nnreal_ennreal
  have hm : AEMeasurable (fun p : ℝ × Ω ↦ (h p.1 : ℝ≥0∞)⁻¹ * ‖F p.1 p.2‖ₑ ^ 2) (ν.prod P) :=
    (hhe.comp measurable_fst).inv.aemeasurable.mul (hF.eNorm.pow_const 2)
  -- the inequality of Cauchy and Schwarz with the weight `h`
  have hcs : ∀ᵐ ω ∂P, ‖∫ u, F u ω ∂ν‖ₑ ^ 2 ≤
      (∫⁻ u, h u ∂ν) * ∫⁻ u, (h u : ℝ≥0∞)⁻¹ * ‖F u ω‖ₑ ^ 2 ∂ν := by
    filter_upwards [hF.prod_swap.prodMk_left] with ω hω
    have hω' : AEMeasurable (fun u ↦ ‖F u ω‖ₑ) ν := hω.eNorm
    calc _ ≤ (∫⁻ u, ‖F u ω‖ₑ ∂ν) ^ 2 := by gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = (∫⁻ u, (h u : ℝ≥0∞) ^ (1 / 2 : ℝ) * (((h u : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ * ‖F u ω‖ₑ) ∂ν) ^
            2 := by
          congr 1
          refine lintegral_congr_ae (hh₀.mono fun u hu ↦ ?_)
          have h₁ : (h u : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ 0 := by simp [hu]
          have h₂ : (h u : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ∞ := by simp
          simp only
          rw [← mul_assoc, ENNReal.mul_inv_cancel h₁ h₂, one_mul]
      _ ≤ (∫⁻ u, ((h u : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 ∂ν) *
            ∫⁻ u, (((h u : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ * ‖F u ω‖ₑ) ^ 2 ∂ν :=
          lintegral_mul_sq_le (hhe.pow_const _).aemeasurable
            ((hhe.pow_const _).inv.aemeasurable.mul hω')
      _ = _ := by simp only [mul_pow, ← ENNReal.inv_pow, rpow_half_sq]
  have hJ : AEStronglyMeasurable (fun ω ↦ ∫ u, F u ω ∂ν) P := hF.prod_swap.integral_prod_right'
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hJ]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc _ ≤ ∫⁻ ω, (∫⁻ u, h u ∂ν) * ∫⁻ u, (h u : ℝ≥0∞)⁻¹ * ‖F u ω‖ₑ ^ 2 ∂ν ∂P := lintegral_mono_ae hcs
    _ = (∫⁻ u, h u ∂ν) * ∫⁻ u, (h u : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖F u ω‖ₑ ^ 2 ∂P ∂ν := by
        rw [lintegral_const_mul' _ _ hhi, ← lintegral_lintegral_swap hm]
        congr 1
        refine lintegral_congr_ae (hh₀.mono fun u hu ↦ ?_)
        exact lintegral_const_mul' _ _ (by simp [hu])
    _ ≤ (∫⁻ u, h u ∂ν) * ∫⁻ u, h u ∂ν := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [hh₀, hFh] with u hu hFu
        have h₁ : (h u : ℝ≥0∞) ≠ 0 := by simp [hu]
        calc _ ≤ (h u : ℝ≥0∞)⁻¹ * (h u : ℝ≥0∞) ^ 2 := mul_le_mul' le_rfl hFu
          _ = h u := by rw [sq, ← mul_assoc, ENNReal.inv_mul_cancel h₁ (by simp), one_mul]
    _ < ∞ := ENNReal.mul_lt_top hhi.lt_top hhi.lt_top

/-- The mean of `Z` times such an integral is the integral of the means. -/
theorem integral_mul_integral (hF : AEStronglyMeasurable (Function.uncurry F) (ν.prod P))
    (hhi : ∫⁻ u, h u ∂ν ≠ ∞) (hFh : ∀ᵐ u ∂ν, ∫⁻ ω, ‖F u ω‖ₑ ^ 2 ∂P ≤ (h u : ℝ≥0∞) ^ 2)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, Z ω * ∫ u, F u ω ∂ν ∂P = ∫ u, ∫ ω, Z ω * F u ω ∂P ∂ν := by
  have hm : AEStronglyMeasurable (Function.uncurry fun u ω ↦ Z ω * F u ω) (ν.prod P) :=
    (hZ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul hF
  have hZ₂ : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞ := by
    have h₁ := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hZ.aestronglyMeasurable).mp hZ
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h₁
  have hint : Integrable (Function.uncurry fun u ω ↦ Z ω * F u ω) (ν.prod P) := by
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    have hone : ∀ᵐ u ∂ν, ∫⁻ ω, ‖Z ω * F u ω‖ₑ ∂P ≤
        (∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) * h u := by
      filter_upwards [hFh, hF.prodMk_left] with u hu hFu
      have hFu' : AEStronglyMeasurable (F u) P := hFu
      have h₁ := lintegral_mul_sq_le hZ.aestronglyMeasurable.eNorm hFu'.eNorm
      have h₂ : (∫⁻ ω, ‖Z ω * F u ω‖ₑ ∂P) ^ 2 ≤
          ((∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) * h u) ^ 2 := by
        rw [mul_pow, rpow_half_sq]
        simp only [eNorm_mul]
        exact h₁.trans (by gcongr)
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h₂
    refine (lintegral_mono_ae hone).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hZ₂.ne)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hZ₂.ne) hhi.lt_top
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap hint).symm

end integral

/-- A process with almost surely continuous paths is jointly measurable. -/
theorem aestronglyMeasurable_uncurry {B : ℝ≥0 → Ω → ℝ} [SFinite P] (hB : ∀ x, AEMeasurable (B x) P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) (x : ℝ) : AEStronglyMeasurable
      (Function.uncurry fun u ω ↦ B u.toNNReal ω) ((volume.restrict (Ioc 0 x)).prod P) := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = volume.restrict (Ioc 0 x) := ⟨_, rfl⟩
  have hν₀ : ∀ᵐ u ∂ν, 0 < u := by
    rw [hν]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hu.1
  rw [← hν]
  have : SFinite ν := hν ▸ inferInstance
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (p : ℝ × Ω) ↦ B (dyadicFloor n p.1).toNNReal p.2) (fun n ↦ ?_) ?_
  · obtain ⟨G, hG⟩ : ∃ G : ℕ → Ω → ℝ, ∀ k, G k = (hB ((k : ℝ) / 2 ^ n).toNNReal).mk _ :=
      ⟨_, fun _ ↦ rfl⟩
    have hGm : Measurable fun p : ℕ × Ω ↦ G p.1 p.2 :=
      measurable_from_prod_countable_right fun k ↦
        (hG k ▸ (hB _).measurable_mk : Measurable (G k))
    have hG' : Measurable fun p : ℝ × Ω ↦ G ⌊p.1 * 2 ^ n⌋₊ p.2 :=
      hGm.comp ((Nat.measurable_floor.comp (measurable_fst.mul_const _)).prodMk measurable_snd)
    refine ⟨_, hG'.stronglyMeasurable, ?_⟩
    have h₁ : ∀ᵐ ω ∂P, ∀ k : ℕ, B ((k : ℝ) / 2 ^ n).toNNReal ω = G k ω := ae_all_iff.mpr fun k ↦ by
      rw [hG]
      exact (hB _).ae_eq_mk
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h₁] with p hp
    exact hp _
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hc,
      Measure.quasiMeasurePreserving_fst.ae hν₀] with p hp hp₀
    exact (hp.tendsto _).comp
      ((continuous_real_toNNReal.tendsto _).comp (tendsto_dyadicFloor hp₀.le))

end TimeMonotoneODEs
