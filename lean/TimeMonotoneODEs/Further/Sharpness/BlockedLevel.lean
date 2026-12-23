/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Peano
public import TimeMonotoneODEs.Further.Sharpness.Field
public import TimeMonotoneODEs.Further.Sharpness.Profile

/-!
# Two solutions at a blocked level with open levels around it

Let the level `x` be blocked, `f T x ≤ 0`, while from an earlier time `σ` on almost every level near
`x` is open, `f σ > 0`. Then some time-monotone field with the zero path of `f` has two solutions
from each start just below `x`, or at `x`: one waits at or below `x`, and one crosses it
(`exists_two_solutions_of_blocked_level`). Both parts of `Sharpness.lean` that concern levels at or
above the start use this: a level at which (Z) fails, and a start that is not blocked above.

The field is the capped distance to `{f ≤ 0}`, or a profile switched on after `σ`, whichever is
larger. The profile (`Sharpness/Profile.lean`) vanishes only at the levels that are blocked at `σ`,
and so slowly that a solution crosses them in finite time.
-/

@[expose] public section

open Set MeasureTheory Function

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

/-- Let `x` be blocked at the time `T`, and let almost every level of `[a, b]`, an interval that
holds `x`, be open at a time `σ < T`. Some time-monotone field with the zero path of `f` has two
solutions from each start `(τ, ξ)` with `ξ ≤ x` close to `x`: one is above `x` at a time when the
other is not. -/
theorem exists_two_solutions_of_blocked_level (hf : TimeMonotone f) {x τ T a b : ℝ} (hσT : σ < T)
    (hτT : τ < T) (hx : f T x ≤ 0) (hax : a ≤ x) (hxb : x < b)
    (hnull : volume {y | y ∈ Icc a b ∧ f σ y ≤ 0} = 0) :
    ∃ g : ℝ → ℝ → ℝ, TimeMonotone g ∧ zeroPath g = zeroPath f ∧
      ∃ δ > 0, ∀ ξ ∈ Icc a x, x - δ < ξ → ∃ φ₁ φ₂ : ℝ → ℝ, IsSolution g τ ξ T φ₁ ∧
        IsSolution g τ ξ T φ₂ ∧ ∃ t ∈ Ico τ T, φ₂ t ≤ x ∧ x < φ₁ t := by
  have hne : ∃ t x, f t x ≤ 0 := ⟨T, x, hx⟩
  -- the profile: zero exactly at the blocked levels `B`, with `1 / profile` integrable on `[a, b]`
  set B : Set ℝ := {y | f σ y ≤ 0}
  have hBc : IsClosed B := isClosed_le (hf.continuous_level σ) continuous_const
  have hBne : B.Nonempty := ⟨x, (hf.mono x hσT.le).trans hx⟩
  have hBnull : volume (B ∩ Icc a b) = 0 := by
    rwa [inter_comm]
  choose δ hδ hδ2 hδvol using exists_radius hBc hBnull
  set g := crossingField f σ (profile B δ)
  have hg : TimeMonotone g :=
    timeMonotone_crossingField hf hne (continuous_profile hδ) (profile_nonneg hδ)
  have hgf : ∀ t y, g t y ≤ 0 ↔ f t y ≤ 0 :=
    crossingField_nonpos_iff hf hne fun y hy ↦ profile_eq_zero hy
  have hgL : ∀ t ∈ Icc τ T, ∀ y, |g t y| ≤ 2 := fun t _ y ↦ by
    rw [abs_of_nonneg (crossingField_nonneg t y)]
    exact max_le ((distNonpos_le_one t y).trans one_le_two)
      ((mul_le_of_le_one_left (profile_nonneg hδ y) (min_le_left _ _)).trans (profile_le_two hδ y))
  -- from a time `s > σ` on, `g ≥ k := c · profile`; and there is time left between `s` and `t₁`
  obtain ⟨s, hms, hsT⟩ := exists_between (max_lt hσT hτT)
  obtain ⟨t₁, hst₁, ht₁T⟩ := exists_between hsT
  have hσs : σ < s := (le_max_left _ _).trans_lt hms
  have hτs : τ < s := (le_max_right _ _).trans_lt hms
  obtain ⟨c, hc_def⟩ : ∃ c, c = min 1 (max 0 (s - σ)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; exact lt_min one_pos (lt_max_of_lt_right (by linarith))
  set k : ℝ → ℝ := fun y ↦ c * profile B δ y
  have hgk : ∀ t ∈ Icc s T, ∀ y, k y ≤ g t y := fun t ht y ↦ by
    refine le_max_of_le_right (mul_le_mul_of_nonneg_right ?_ (profile_nonneg hδ y))
    rw [hc_def]
    have := ht.1
    gcongr
  have hint : IntegrableOn (fun y ↦ 1 / k y) (Icc a b) := by
    rw [IntegrableOn]
    simpa [k, mul_comm] using (integrableOn_inv_profile hδ hδ2 hBne hδvol).const_mul c⁻¹
  have hkne : ∀ᵐ y, y ∈ Icc a b → k y ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyI
    exact (mul_pos hc (profile_pos hδ hBc hBne fun hyB ↦ hy ⟨hyI, hyB⟩)).ne'
  -- near `x`, `∫ dy / k` is less than the time left
  have hii : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, IntervalIntegrable (fun u ↦ 1 / k u) volume y z :=
    fun y hy z hz ↦ (hint.mono_set (ordConnected_Icc.uIcc_subset hy hz)).intervalIntegrable
  have hab : a ≤ b := hax.trans hxb.le
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hxI : x ∈ Icc a b := ⟨hax, hxb.le⟩
  have hP : ContinuousWithinAt (fun y ↦ ∫ u in a..y, 1 / k u) (Icc a b) x := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rwa [uIcc_of_le hab] : IntegrableOn (fun y ↦ 1 / k y) (uIcc a b))
    rw [uIcc_of_le hab] at this
    exact this x hxI
  obtain ⟨η, hη, hηP⟩ := Metric.continuousWithinAt_iff.mp hP ((t₁ - s) / 2) (by linarith)
  refine ⟨g, hg, zeroPath_congr hgf, η, hη, fun ξ hξ hξη ↦ ?_⟩
  obtain ⟨x₁, hxx₁, hx₁⟩ := exists_between (lt_min hxb (show x < x + η by linarith))
  have hx₁I : x₁ ∈ Icc a b := ⟨hax.trans hxx₁.le, (hx₁.trans_le (min_le_left _ _)).le⟩
  have hξI : ξ ∈ Icc a b := ⟨hξ.1, hξ.2.trans hxb.le⟩
  have hsmall : ∫ u in ξ..x₁, 1 / k u < t₁ - s := by
    have h1 := hηP hx₁I (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx₁.trans_le (min_le_right _ _)])
    have h2 := hηP hξI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.2])
    rw [Real.dist_eq, abs_lt] at h1 h2
    rw [← intervalIntegral.integral_interval_sub_left (hii a haI x₁ hx₁I) (hii a haI ξ hξI)]
    linarith [h1.2, h2.1]
  -- one solution crosses, and one stays at or below the zero level `x`
  obtain ⟨φ₁, h₁0, h₁, hrise⟩ := exists_solution_le_integral_inv hg.continuous
    ⟨hτs.le, hsT.le⟩ hgL (fun t _ ↦ crossingField_nonneg t)
    (continuous_const.mul (continuous_profile hδ))
    (fun y ↦ mul_nonneg hc.le (profile_nonneg hδ y)) hgk
    (hint.mono_set (Icc_subset_Icc hξI.1 hx₁I.2))
    (hkne.mono fun y hy hyI ↦ hy (Icc_subset_Icc hξI.1 hx₁I.2 hyI))
  obtain ⟨φ₂, h₂0, h₂, hle⟩ := exists_solution_le_const hg.continuous hτT.le hgL hξ.2
    fun t ht ↦ (hgf t x).mpr ((hf.mono x ht.2).trans hx)
  have ht₁ : t₁ ∈ Ico τ T := ⟨(hτs.trans hst₁).le, ht₁T⟩
  refine ⟨φ₁, φ₂, ⟨h₁0, fun t ht ↦ (h₁ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩,
    ⟨h₂0, fun t ht ↦ (h₂ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩, t₁, ht₁,
    hle t₁ (Ico_subset_Icc_self ht₁), hxx₁.trans_le (not_lt.mp fun hlt ↦ ?_)⟩
  exact (hrise t₁ ⟨hst₁.le, ht₁T.le⟩ x₁ ⟨hξ.2.trans hxx₁.le, le_rfl⟩ hlt).not_gt hsmall

end TimeMonotoneODEs
