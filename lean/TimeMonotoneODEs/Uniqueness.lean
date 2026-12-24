/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Uniqueness.Comparison
public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# Forward uniqueness

## Main statements

* `uniqueness`: if `f` is time-monotone with (Z), and (P) holds at the start, then any two
  solutions from `(τ, ξ)` agree wherever both are defined.
* `monotoneOn_solution`: under the same hypotheses, every solution is non-decreasing.
* `positiveBelowStart_of_arrives`: at every start where a solution arrives from below, `f τ ·` is
  positive at almost every level just below `ξ` (Proposition 1).
* `PositiveBelowStart.blockedBelowAbove`: with (Z) at `ξ`, this gives (P).

## Implementation notes

The barrier need not be finite. Every solution is within the bounds
(`IsSolution.withinBounds`, in `Uniqueness/WithinBounds.lean`), and two solutions within the bounds
agree (`eqOn_of_withinBounds`, in `Uniqueness/Comparison.lean`).

## References

* `maths/3-uniqueness.md`, Theorem 1 and Proposition 1
-/

@[expose] public section

open Set MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T T₁ T₂ : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

/-- Forward uniqueness: under (P) and (Z), two solutions agree wherever both are defined. -/
theorem uniqueness (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) :=
  eqOn_of_withinBounds hf (hP.nonneg hf) h₁ (h₁.withinBounds hf hP hZ) h₂
    (h₂.withinBounds hf hP hZ)

/-- Under (P) and (Z), every solution is non-decreasing. -/
theorem monotoneOn_solution (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (hφ : IsSolution f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  monotoneOn_of_withinBounds hf (hP.nonneg hf) hφ (hφ.withinBounds hf hP hZ)

/-- Every start where a solution arrives from below satisfies the earlier form of (P): if a solution
from `(t₀, x₀)` is above `x₀` at a later time `τ`, then `f τ ·` is positive at almost every level
just below `φ τ`. -/
theorem positiveBelowStart_of_arrives (hf : TimeMonotone f) {t₀ x₀ : ℝ}
    (hφ : IsSolution f t₀ x₀ T φ) (hτ : τ ∈ Ioo t₀ T) (hx₀ : x₀ < φ τ) :
    PositiveBelowStart f τ (φ τ) := by
  have hsub : Icc t₀ τ ⊆ Ico t₀ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  have cφ : ContinuousOn φ (Icc t₀ τ) :=
    fun t ht ↦ (hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub
  -- a level `y` with `f τ y ≤ 0` is a critical value: where the solution first comes to `y`,
  -- `0 ≤ f u y ≤ f τ y ≤ 0`
  have hnull : volume {y | y ∈ Ioo x₀ (φ τ) ∧ f τ y ≤ 0} = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_critical_values hφ hsub)
    obtain ⟨u, hu, hφu, hbelow⟩ :=
      exists_first_reach cφ (by rw [hφ.init]; exact hy.1.1) hy.1.2.le hτ.1.le
    have h0 := nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow
    refine ⟨u, ⟨⟨hu.1.le, hu.2⟩, ?_⟩, hφu⟩
    rw [hφu]
    linarith [hf.mono y hu.2, hy.2]
  refine positiveBelowStart_iff.mpr ⟨φ τ - x₀, by linarith, ?_⟩
  rw [sub_sub_cancel]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyI
  exact not_le.mp fun hle ↦ hy ⟨hyI, hle⟩

/-- Under (Z) at `ξ`, positivity at almost every level just below the start gives (P): the levels
that keep `ζ ξ` an essential upper limit lie above `ξ`. -/
theorem PositiveBelowStart.blockedBelowAbove (hf : TimeMonotone f)
    (hP : PositiveBelowStart f τ ξ) (hZ : zeroPath f ξ = essLimsup (zeroPath f) ξ) :
    BlockedBelowAbove f τ ξ := by
  refine ⟨hP.blocked_below, fun hτ s hs ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hpos⟩ := positiveBelowStart_iff.mp hP
  -- a time `t` after `s` and `τ` at which `ξ` is a zero level
  obtain ⟨t, hst, hτt, htζ⟩ : ∃ t : ℝ, s < t ∧ τ < t ∧ (t : EReal) < zeroPath f ξ := by
    rcases le_total s τ with h | h
    · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hτ
      exact ⟨t, h.trans_lt (EReal.coe_lt_coe_iff.mp h1), EReal.coe_lt_coe_iff.mp h1, h2⟩
    · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hs
      exact ⟨t, EReal.coe_lt_coe_iff.mp h1, h.trans_lt (EReal.coe_lt_coe_iff.mp h1), h2⟩
  have hA : volume {z | z ∈ Ioo (ξ - δ) ξ ∧ f τ z ≤ 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hpos.mono fun z hz hz' ↦ (hz hz'.1).not_ge hz'.2)
  -- near `ξ`, the levels at which `f (max s τ) ·` is not positive lie above `ξ`, up to null sets
  refine pos_iff_ne_zero.mpr fun hR ↦ (volume_pos_of_eq_essLimsup hf hZ (max_lt hst hτt)
    ((le_zeroPath_iff hf).mp htζ.le) (lt_min hε hδ)).ne' (measure_mono_null (fun z hz ↦ ?_)
      (measure_union_null (measure_union_null hA (measure_singleton ξ)) hR))
  rcases lt_trichotomy z ξ with hz' | hz' | hz'
  · exact Or.inl (Or.inl ⟨⟨by linarith [hz.1.1, min_le_right ε δ], hz'⟩,
      by linarith [hf.mono z (le_max_right s τ), hz.2]⟩)
  · exact Or.inl (Or.inr hz')
  · exact Or.inr ⟨⟨hz', by linarith [hz.1.2, min_le_left ε δ]⟩,
      by linarith [hf.mono z (le_max_left s τ), hz.2]⟩

/-- **Result 1 where `f > 0`.** Under (Z) at every level, solutions are unique from every start
where the field is positive. -/
theorem uniqueness_of_pos (hf : TimeMonotone f) (hZ : ∀ x, zeroPath f x = essLimsup (zeroPath f) x)
    (h : 0 < f τ ξ) (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) :=
  uniqueness hf (BlockedBelowAbove.of_pos hf h) (fun x _ _ ↦ hZ x) h₁ h₂

/-- **Result 1 where a solution arrives.** Under (Z) at every level, solutions are unique from
every start where a solution arrives from below: from an earlier time `t₀` and a lower level
`x₀`. -/
theorem uniqueness_of_arrives (hf : TimeMonotone f)
    (hZ : ∀ x, zeroPath f x = essLimsup (zeroPath f) x) {t₀ x₀ : ℝ} (hφ : IsSolution f t₀ x₀ T φ)
    (hτ : τ ∈ Ioo t₀ T) (hx₀ : x₀ < φ τ) (h₁ : IsSolution f τ (φ τ) T₁ φ₁)
    (h₂ : IsSolution f τ (φ τ) T₂ φ₂) : EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) :=
  uniqueness hf ((positiveBelowStart_of_arrives hf hφ hτ hx₀).blockedBelowAbove hf (hZ _))
    (fun x _ _ ↦ hZ x) h₁ h₂

end TimeMonotoneODEs
