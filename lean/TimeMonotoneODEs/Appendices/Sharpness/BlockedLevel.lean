/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Peano
public import TimeMonotoneODEs.Appendices.Sharpness.Field
public import TimeMonotoneODEs.Appendices.Sharpness.Profile

/-!
# Two solutions at a blocked level with open levels around it

Let the level `x` be blocked, `f T x ≤ 0`, while from an earlier time `σ` on almost every level near
`x` is open, `f σ > 0`. Then some time-monotone field with the zero path of `f` has two solutions
from each start below `x` in that interval, or at `x`: one stays at or below `x`, and one crosses it
(`exists_two_solutions_of_blocked_level`). Both parts of `Sharpness.lean` that concern levels at or
above the start use this: a level at which (Z) fails, and a start that is not blocked above.

The field is the capped distance to `{f ≤ 0}`, or a profile switched on after `σ`, whichever is
larger. The profile (`Sharpness/Profile.lean`) vanishes only at the levels that are blocked at `σ`,
and so slowly that a solution crosses them in finite time.
-/

@[expose] public section

open Set MeasureTheory Function Filter

namespace TimeMonotoneODEs

/-- The capped distance to `{f ≤ 0}`, or the profile `h` switched on after the time `σ`, whichever
is larger. -/
noncomputable def crossingField (f : ℝ → ℝ → ℝ) (σ : ℝ) (h : ℝ → ℝ) (t y : ℝ) : ℝ :=
  max (distNonpos f t y) (min 1 (max 0 (t - σ)) * h y)

variable {f : ℝ → ℝ → ℝ} {σ : ℝ} {h : ℝ → ℝ}

theorem crossingField_nonneg (t y : ℝ) : 0 ≤ crossingField f σ h t y :=
  le_max_of_le_left (distNonpos_nonneg t y)

theorem timeMonotone_crossingField (hf : TimeMonotone f) (hne : ∃ t x, f t x ≤ 0)
    (hh : Continuous h) (hh0 : ∀ y, 0 ≤ h y) : TimeMonotone (crossingField f σ h) where
  continuous := continuous_distNonpos.max
    ((continuous_const.min (continuous_const.max (continuous_fst.sub continuous_const))).mul
      (hh.comp continuous_snd))
  monotone := fun _ _ hst y ↦ max_le_max (monotone_distNonpos hf hne hst y)
    (mul_le_mul_of_nonneg_right (by gcongr) (hh0 y))

/-- If the profile vanishes at the levels that are blocked at the time `σ`, the crossing field is
not positive exactly where `f` is not. -/
theorem crossingField_nonpos_iff (hf : TimeMonotone f) (hne : ∃ t x, f t x ≤ 0)
    (hh : ∀ y, f σ y ≤ 0 → h y = 0) (t y : ℝ) : crossingField f σ h t y ≤ 0 ↔ f t y ≤ 0 := by
  refine ⟨fun hle ↦ not_lt.mp fun hpos ↦ ?_, fun hle ↦ ?_⟩
  · exact (lt_max_of_lt_left (distNonpos_pos hf hne hpos)).not_ge hle
  · refine max_le (distNonpos_eq_zero hle).le (le_of_eq ?_)
    rcases le_total t σ with hts | hts
    · simp [hts]
    · rw [hh y ((hf.mono y hts).trans hle), mul_zero]

/-- Let `x` be blocked at the time `T`, and let almost every level of `[a, b]`, where
`x < b`, be open at a time `σ < T`. Some time-monotone field with the zero path of `f` has two
solutions from each start `(τ, ξ)` with `ξ ∈ [a, x]`: one is above `x` at a time when the other is
not. -/
theorem exists_two_solutions_of_blocked_level (hf : TimeMonotone f) {x τ T a b : ℝ} (hσT : σ < T)
    (hτT : τ < T) (hx : f T x ≤ 0) (hxb : x < b)
    (hnull : volume {y | y ∈ Icc a b ∧ f σ y ≤ 0} = 0) :
    ∃ g : ℝ → ℝ → ℝ, TimeMonotone g ∧ zeroPath g = zeroPath f ∧
      ∀ ξ ∈ Icc a x, ∃ φ₁ φ₂ : ℝ → ℝ, IsSolution g τ ξ T φ₁ ∧
        IsSolution g τ ξ T φ₂ ∧ ∃ t ∈ Ico τ T, φ₂ t ≤ x ∧ x < φ₁ t := by
  have hne : ∃ t x, f t x ≤ 0 := ⟨T, x, hx⟩
  -- the profile: zero exactly at the blocked levels `B`, with `1 / profile` integrable on `[a, b]`
  set B : Set ℝ := {y | f σ y ≤ 0}
  have hBc : IsClosed B := isClosed_le (hf.continuous_level σ) continuous_const
  have hBne : B.Nonempty := ⟨x, (hf.mono x hσT.le).trans hx⟩
  have hBnull : volume (B ∩ Icc a b) = 0 := by
    rwa [inter_comm]
  choose δ hδ hδ2 hδvol using exists_radius hBc hBnull
  -- a time `s > σ`, with some time left between `s` and `t₁`
  obtain ⟨s, hms, hsT⟩ := exists_between (max_lt hσT hτT)
  obtain ⟨t₁, hst₁, ht₁T⟩ := exists_between hsT
  have hσs : σ < s := (le_max_left _ _).trans_lt hms
  have hτs : τ < s := (le_max_right _ _).trans_lt hms
  obtain ⟨c, hc_def⟩ : ∃ c, c = min 1 (max 0 (s - σ)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; exact lt_min one_pos (lt_max_of_lt_right (by linarith))
  -- a factor `K` so large that a solution with slope `c K · profile` passes `[a, b]` in that time
  have hint := integrableOn_inv_profile hδ hδ2 hBne hδvol
  obtain ⟨K, hK, hKt⟩ : ∃ K > 0, (c * K)⁻¹ * ∫ y in Icc a b, 1 / profile B δ y < t₁ - s := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)).mul_const
      (∫ y in Icc a b, 1 / profile B δ y)
    rw [zero_mul] at h
    exact ((eventually_gt_atTop 0).and (h.eventually_lt_const (sub_pos.mpr hst₁))).exists
  set g := crossingField f σ fun y ↦ K * profile B δ y
  have hpr (y : ℝ) : 0 ≤ K * profile B δ y := mul_nonneg hK.le (profile_nonneg hδ y)
  have hprc : Continuous fun y ↦ K * profile B δ y := continuous_const.mul (continuous_profile hδ)
  have hg : TimeMonotone g := timeMonotone_crossingField hf hne hprc hpr
  have hgf : ∀ t y, g t y ≤ 0 ↔ f t y ≤ 0 :=
    crossingField_nonpos_iff hf hne fun y hy ↦ by rw [profile_eq_zero hy, mul_zero]
  have hgL : ∀ t ∈ Icc τ T, ∀ y, |g t y| ≤ max 1 (K * 2) := fun t _ y ↦ by
    rw [abs_of_nonneg (crossingField_nonneg t y)]
    exact max_le_max (distNonpos_le_one t y) <|
      (mul_le_of_le_one_left (hpr y) (min_le_left _ _)).trans (by gcongr; exact profile_le_two hδ y)
  -- from the time `s` on, `g ≥ k := c K · profile`
  set k : ℝ → ℝ := fun y ↦ c * (K * profile B δ y)
  have hgk : ∀ t ∈ Icc s T, ∀ y, k y ≤ g t y := fun t ht y ↦ by
    refine le_max_of_le_right (mul_le_mul_of_nonneg_right ?_ (hpr y))
    rw [hc_def]
    have := ht.1
    gcongr
  have hk (y : ℝ) : 1 / k y = (c * K)⁻¹ * (1 / profile B δ y) := by
    simp only [k, ← mul_assoc, one_div, mul_inv]
  have hintk : IntegrableOn (fun y ↦ 1 / k y) (Icc a b) := by
    simp only [hk]
    exact hint.const_mul _
  have hkne : ∀ᵐ y, y ∈ Icc a b → k y ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyI
    exact (mul_pos hc (mul_pos hK (profile_pos hδ hBc hBne fun hyB ↦ hy ⟨hyI, hyB⟩))).ne'
  refine ⟨g, hg, zeroPath_congr hgf, fun ξ hξ ↦ ?_⟩
  have hsub : Icc ξ b ⊆ Icc a b := Icc_subset_Icc_left hξ.1
  have hξb : ξ ≤ b := hξ.2.trans hxb.le
  have hsmall : ∫ u in ξ..b, 1 / k u < t₁ - s := by
    refine lt_of_le_of_lt ?_ hKt
    rw [intervalIntegral.integral_of_le hξb, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    simp only [← hk]
    exact setIntegral_mono_set hintk (ae_of_all _ fun y ↦ one_div_nonneg.mpr
      (mul_nonneg hc.le (hpr y))) (ae_of_all _ hsub)
  -- one solution crosses, and one stays at or below the zero level `x`
  obtain ⟨φ₁, h₁0, h₁, hrise⟩ := exists_solution_le_integral_inv hg.continuous
    ⟨hτs.le, hsT.le⟩ hgL (fun t _ ↦ crossingField_nonneg t) (continuous_const.mul hprc)
    (fun y ↦ mul_nonneg hc.le (hpr y)) hgk (hintk.mono_set hsub)
    (hkne.mono fun y hy hyI ↦ hy (hsub hyI))
  obtain ⟨φ₂, h₂0, h₂, hle⟩ := exists_solution_le_const hg.continuous hτT.le hgL hξ.2
    fun t ht ↦ (hgf t x).mpr ((hf.mono x ht.2).trans hx)
  have ht₁ : t₁ ∈ Ico τ T := ⟨(hτs.trans hst₁).le, ht₁T⟩
  refine ⟨φ₁, φ₂, ⟨h₁0, fun t ht ↦ (h₁ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩,
    ⟨h₂0, fun t ht ↦ (h₂ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩, t₁, ht₁,
    hle t₁ (Ico_subset_Icc_self ht₁), hxb.trans_le (not_lt.mp fun hlt ↦ ?_)⟩
  exact (hrise t₁ ⟨hst₁.le, ht₁T.le⟩ b ⟨hξb, le_rfl⟩ hlt).not_gt hsmall

end TimeMonotoneODEs
