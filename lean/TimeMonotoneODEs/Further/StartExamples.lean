/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.Examples
public import TimeMonotoneODEs.Further.ParabolaTest
public import TimeMonotoneODEs.Further.Starts

/-!
# The classes of starts are different

Five classes of starts, each contained in the next: those where the field is positive, those where
a solution arrives from below, those with `f τ · > 0` at almost every level just below `ξ`, those
with (P), and the viable ones. Each theorem below gives a start in one class that is not in the one
before. All fields are strictly increasing in time, so they satisfy (Z).

## Main statements

* `BlockedBelowAbove.viable`: (P) holds only at viable starts, where the field is positive, or on
  the boundary of `{f ≤ 0}`.
* `exists_arrives_not_pos`, `exists_positiveBelowStart_not_arrives`,
  `exists_blockedBelowAbove_not_positiveBelowStart`, `exists_viable_not_blockedBelowAbove`: the
  classes are different.

## References

* `maths/c-other-starts.md`
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- A start with (P) is viable: the field is positive there, or the start is on the boundary of
`{f ≤ 0}`. -/
theorem BlockedBelowAbove.viable (hP : BlockedBelowAbove f τ ξ) :
    0 < f τ ξ ∨ (τ, ξ) ∈ frontier {p : ℝ × ℝ | f p.1 p.2 ≤ 0} := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (not_lt.mp h), ?_⟩
  obtain ⟨c, -, hfreq⟩ := hP.blocked_below
  have hline : Tendsto (fun s : ℝ ↦ ((τ + c * s, ξ - s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (τ, ξ)) := by
    have : Continuous fun s : ℝ ↦ ((τ + c * s, ξ - s) : ℝ × ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_iff_frequently.mpr
    (hline.frequently (hfreq.mono fun s hs ↦ (not_le.mpr hs : ¬ f (τ + c * s) (ξ - s) ≤ 0)))

/-- For the field `t + 3 √(-x)`, the solution `-t²` arrives at `(0, 0)`, where the field is
zero. -/
theorem exists_arrives_not_pos : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧ StrictInTime f ∧
    ArrivesFromBelow f 0 0 ∧ f 0 0 = 0 := by
  have hc : Continuous (uncurry fun t x : ℝ ↦ t + 3 * √(-x)) := by unfold uncurry; fun_prop
  refine ⟨fun t x ↦ t + 3 * √(-x), ⟨hc, fun s t hst x ↦ by simpa using hst⟩,
    fun x s t hst ↦ by simpa using hst, ?_, by simp⟩
  refine (arrivesFromBelow_iff hc).mpr ⟨-1, by norm_num, fun t ↦ -t ^ 2, by norm_num, by norm_num,
    fun t ht ↦ ?_⟩
  have hroot : √(- -t ^ 2) = -t := by
    rw [neg_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos ht.2]
  simp only [hroot]
  convert! (hasDerivAt_pow 2 t).neg.hasDerivWithinAt (s := Icc (-1) 0) using 1
  norm_num
  ring

/-- For the field `t - x`, no solution arrives at `(0, 0)` from below, although `f 0 · > 0` at the
levels below `0`. -/
theorem exists_positiveBelowStart_not_arrives : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    StrictInTime f ∧ PositiveBelowStart f 0 0 ∧ ¬ ArrivesFromBelow f 0 0 := by
  have hf : TimeMonotone fun t x : ℝ ↦ t - x :=
    ⟨by unfold uncurry; fun_prop, fun s t hst x ↦ by simpa using hst⟩
  refine ⟨_, hf, fun x s t hst ↦ by simpa using hst,
    .of_forall (eventually_mem_nhdsWithin.mono fun x hx ↦ by simpa using hx), ?_⟩
  refine not_arrivesFromBelow_of_le_parabola (a := 1) (δ := 1) (C := 1) hf one_pos one_pos
    (by norm_num) fun x hx t _ ↦ ?_
  have : -x ≤ √(0 - x) := by
    rw [zero_sub]
    exact Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
  linarith

/-- For the field `t + x sin (1 / x)` at `x < 0`, and `t` at `x ≥ 0`, (P) holds at `(0, 0)`, but
`f 0 · < 0` on intervals of levels arbitrarily close below `0`. -/
theorem exists_blockedBelowAbove_not_positiveBelowStart : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    StrictInTime f ∧ BlockedBelowAbove f 0 0 ∧ ¬ PositiveBelowStart f 0 0 := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun x ↦ min x 0 * Real.sin x⁻¹ := ⟨_, rfl⟩
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : h 0 = 0 := by simp [hh]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun x ↦ |x|) (fun x ↦ ?_)
        (by simpa using (continuous_abs (G := ℝ)).tendsto 0)
      rw [hh, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h₁ : |min x 0| ≤ |x| := by
        rcases le_total x 0 with h | h
        · rw [min_eq_left h]
        · simp [min_eq_right h]
      exact (mul_le_mul h₁ (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)).trans_eq
        (mul_one _)
    · rw [hh]
      fun_prop (disch := assumption)
  have hf : TimeMonotone fun t x ↦ t + h x :=
    ⟨continuous_fst.add (hcont.comp continuous_snd), fun s t hst x ↦ by simpa using hst⟩
  -- at the level `-1 / u`, the field at the time `0` is `sin u / u`
  have hval {u : ℝ} (hu : 0 < u) : h (-u⁻¹) = Real.sin u / u := by
    simp only [hh]
    rw [min_eq_left (by simpa using hu.le), inv_neg, inv_inv, Real.sin_neg]
    ring
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine ⟨_, hf, fun x s t hst ↦ by simpa using hst, ⟨⟨0, le_rfl, ?_⟩, fun h₀ ↦ ?_⟩, fun hpos ↦ ?_⟩
  · -- `sin u = 1` at `u = π / 2 + 2 n π`
    have hu : Tendsto (fun n : ℕ ↦ (Real.pi / 2 + n * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left _ _ hlim)
    refine hu.frequently (Frequently.of_forall fun n ↦ ?_)
    have hn : 0 < Real.pi / 2 + n * (2 * Real.pi) := by positivity
    simp only [zero_mul, zero_add, zero_sub]
    rw [hval hn, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    positivity
  · obtain ⟨t, h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.mp h₀
    have := (le_zeroPath_iff hf).mp h₂.le
    simp only [hh, min_self, zero_mul, add_zero] at this
    exact absurd (EReal.coe_lt_coe_iff.mp h₁) this.not_gt
  · -- `sin u = -1` at `u = - π / 2 + 2 n π`
    obtain ⟨δ, hδ, hae⟩ := positiveBelowStart_iff.mp hpos
    have hu : Tendsto (fun n : ℕ ↦ (-(Real.pi / 2) + n * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left _ _ hlim)
    obtain ⟨n, hnδ, hn⟩ := ((hu.eventually (Ioo_mem_nhdsGT hδ)).and
      ((tendsto_atTop_add_const_left _ (-(Real.pi / 2)) hlim).eventually_gt_atTop 0)).exists
    have hneg : h (-(-(Real.pi / 2) + n * (2 * Real.pi))⁻¹) < 0 := by
      rw [hval hn, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      exact div_neg_of_neg_of_pos (by norm_num) hn
    -- the field is negative on an open set there
    have hopen : IsOpen (Ioo (0 - δ) 0 ∩ {x | h x < 0}) :=
      isOpen_Ioo.inter (isOpen_lt hcont continuous_const)
    refine (hopen.measure_pos volume ⟨_, ⟨by linarith [hnδ.2], by linarith [hnδ.1]⟩, hneg⟩).ne' ?_
    refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp hae)
    exact fun hx' : x ∈ Ioo (0 - δ) 0 → 0 < 0 + h x ↦ by linarith [hx' hx.1, mem_ofPred_eq ▸ hx.2]

/-- In the motivating example with zero initial variance, the start is on the zero path, so it is
viable, but for some path `w` (P) fails there. -/
theorem exists_viable_not_blockedBelowAbove : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧ StrictInTime f ∧
    (0, 0) ∈ frontier {p : ℝ × ℝ | f p.1 p.2 ≤ 0} ∧ ¬ BlockedBelowAbove f 0 0 := by
  obtain ⟨w, hw, hw0, hnot⟩ := not_uniqueFrom_pathField one_pos one_pos one_pos
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ 1 * (1 * t - x) + 1 * w x := ⟨_, rfl⟩
  have hfm : TimeMonotone f := hf ▸ ⟨by unfold uncurry; fun_prop, fun s t hst x ↦ by
    simpa using hst⟩
  have hfs : StrictInTime f := fun x s t hst ↦ by simpa [hf] using hst
  rw [← hf] at hnot
  refine ⟨f, hfm, hfs, ?_, fun hP ↦ hnot fun T₁ T₂ φ₁ φ₂ h₁ h₂ ↦
    (uniqueness_of_blocked hfm hP (fun x _ _ ↦ hfs.eq_essLimsup hfm x) h₁ h₂).1⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (by simp [hf, hw0]), mem_closure_iff_frequently.mpr ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine hlim.frequently (Eventually.frequently (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_))
  simpa [hf, hw0] using ht

end TimeMonotoneODEs
