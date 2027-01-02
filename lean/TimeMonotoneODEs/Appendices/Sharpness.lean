/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.Conditions
public import TimeMonotoneODEs.Appendices.Existence
public import TimeMonotoneODEs.Appendices.Sharpness.BlockedBelow
public import TimeMonotoneODEs.Appendices.Sharpness.BlockedLevel
public import TimeMonotoneODEs.Appendices.Starts

/-!
# Sharpness of (Z), (M) and (P)

Result 1 assumes (Z), `uniqueness_of_supEqEssSup` (M) at the start, and `uniqueness_of_blocked`, for
all starts, (Z) and (P). These read the field `f` only through its zero path. None can be weakened:
where one fails, some time-monotone field with the same zero path has two different solutions from
one start.

## Main statements

* `sharpness`: if (Z) fails at a level `x`, there are two solutions from a start below `x` at which
  the field is positive.
* `sharpness_of_not_supEqEssSup`: if (M) fails at a start, there are two solutions from that start.
* `sharpness_start`: if (P) fails at a start, there are two solutions from that start.
* `zeroPathEqEssLimsup_tfae`: (Z) at every level is equivalent to uniqueness, for every
  time-monotone field with the given zero path, from each start where the field is positive; and
  from each start where a solution arrives from below.

## Implementation notes

There are two constructions. In `Sharpness/BlockedLevel.lean`, a level is blocked while almost
every level near it is open; one solution stays at the level, and another crosses it. This covers
(Z), (M), and `sharpness_start` where the start is not blocked above. In
`Sharpness/BlockedBelow.lean`, the start is not blocked below, and one solution falls from it.

## References

* `maths/2-uniqueness.md`; `maths/appendices/c-other-starts.md`;
  `maths/appendices/b-ess-lim-sup.md`, Proposition 2
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Sharpness of (M) (`maths/appendices/i-conditions.md`): if (M) fails at a start, some
time-monotone field with the same zero path has two different solutions from that start. -/
theorem sharpness_of_not_supEqEssSup (hf : TimeMonotone f) (hM : ¬ SupEqEssSup f τ ξ) :
    ∃ g : ℝ → ℝ → ℝ, TimeMonotone g ∧ zeroPath g = zeroPath f ∧ ¬ UniqueFrom g τ ξ := by
  rw [supEqEssSup_iff hf] at hM
  push Not at hM
  -- a level `y` is blocked until after the time `s`, when almost all levels of `(ξ, x)` are open
  obtain ⟨y, hy, s, hs, hsy, x, hyx, hnull⟩ := hM
  obtain ⟨T, hsT, hTy⟩ := EReal.lt_iff_exists_real_btwn.mp hsy
  have hsT := EReal.coe_lt_coe_iff.mp hsT
  obtain ⟨b, hyb, hbx⟩ := exists_between hyx
  obtain ⟨g, hg, hgf, hsol⟩ := exists_two_solutions_of_blocked_level hf hsT (hs.trans_lt hsT)
    ((le_zeroPath_iff hf).mp hTy.le) hyb (measure_mono_null (fun z hz ↦
      (eq_or_lt_of_le hz.1.1).imp Eq.symm fun h ↦ ⟨⟨h, hz.1.2.trans_lt hbx⟩, hz.2⟩)
      (measure_union_null (measure_singleton ξ) (nonpos_iff_eq_zero.mp hnull)))
  obtain ⟨φ₁, φ₂, h₁, h₂, t, ht, hle, hlt⟩ := hsol ξ ⟨le_rfl, hy⟩
  exact ⟨g, hg, hgf, fun hu ↦ (hle.trans_lt hlt).ne (hu h₁ h₂ (by simpa using ht)).symm⟩

/-- Sharpness of (Z) (`maths/2-uniqueness.md`): if (Z) fails at a level `x`, some time-monotone
field with the same zero path has two different solutions from a start below `x` at which it is
positive. -/
theorem sharpness (hf : TimeMonotone f) {x : ℝ} (hx : zeroPath f x ≠ essLimsup (zeroPath f) x) :
    ∃ (g : ℝ → ℝ → ℝ) (τ ξ : ℝ), ξ < x ∧ TimeMonotone g ∧ 0 < g τ ξ ∧
      zeroPath g = zeroPath f ∧ ¬ UniqueFrom g τ ξ := by
  obtain ⟨τ, ξ, hξ, hpos, hM⟩ := exists_not_supEqEssSup hf hx
  obtain ⟨g, hg, hgf, hu⟩ := sharpness_of_not_supEqEssSup hf hM
  exact ⟨g, τ, ξ, hξ, hg, by rwa [← zeroPath_lt_iff hg, hgf, zeroPath_lt_iff hf], hgf, hu⟩

/-- Sharpness of (P) (`maths/appendices/c-other-starts.md`): if (P) fails at a start, some
time-monotone field with the same zero path has two different solutions from that start. -/
theorem sharpness_start (hf : TimeMonotone f) (hP : ¬ BlockedBelowAbove f τ ξ) :
    ∃ g : ℝ → ℝ → ℝ, TimeMonotone g ∧ zeroPath g = zeroPath f ∧
      ¬ UniqueFrom g τ ξ := by
  by_cases hbelow : BlockedBelow f τ ξ
  · -- not blocked above: almost every level just above `ξ` is open at a time `s < ζ ξ`
    obtain ⟨hτ, s, hs, ε, hε, hnull⟩ : (τ : EReal) < zeroPath f ξ ∧ ∃ s : ℝ,
        (s : EReal) < zeroPath f ξ ∧ ∃ ε > 0,
          volume {y | y ∈ Ioo ξ (ξ + ε) ∧ f s y ≤ 0} = 0 := by
      by_contra hcon
      push Not at hcon
      exact hP ⟨hbelow, fun hτ s hs ε hε ↦ pos_iff_ne_zero.mpr (hcon hτ s hs ε hε)⟩
    obtain ⟨T, hT, hTξ⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hs hτ)
    obtain ⟨g, hg, hgf, hsol⟩ := exists_two_solutions_of_blocked_level hf
      (EReal.coe_lt_coe_iff.mp ((le_max_left _ _).trans_lt hT))
      (EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hT))
      ((le_zeroPath_iff hf).mp hTξ.le) (show ξ < ξ + ε / 2 by linarith)
      (measure_mono_null (fun y hy ↦ (eq_or_lt_of_le hy.1.1).imp Eq.symm fun h ↦
        ⟨⟨h, by linarith [hy.1.2]⟩, hy.2⟩) (measure_union_null (measure_singleton ξ) hnull))
    obtain ⟨φ₁, φ₂, h₁, h₂, t, ht, hle, hlt⟩ := hsol ξ ⟨le_rfl, le_rfl⟩
    exact ⟨g, hg, hgf, fun hu ↦ (hle.trans_lt hlt).ne (hu h₁ h₂ (by simpa using ht)).symm⟩
  · obtain ⟨g, hg, hgf, T, hT, φ₁, φ₂, h₁, h₂, hlt⟩ :=
      exists_two_solutions_of_not_blocked_below hf hbelow
    obtain ⟨t, ht⟩ := exists_between hT
    exact ⟨g, hg, hgf, fun hu ↦ ((hlt t ht).1.trans_le (hlt t ht).2).ne
      (hu h₁ h₂ (by simpa using Ioo_subset_Ico_self ht))⟩

/-- **(Z) is the condition for uniqueness.** For the zero path of a time-monotone field, (Z) at
every level is equivalent to uniqueness, for every time-monotone field with this zero path, from
each start where the field is positive; and from each start where a solution arrives from below. -/
theorem zeroPathEqEssLimsup_tfae (hf : TimeMonotone f) : List.TFAE
    [ZeroPathEqEssLimsup f,
      ∀ g, TimeMonotone g → zeroPath g = zeroPath f → ∀ τ ξ, 0 < g τ ξ → UniqueFrom g τ ξ,
      ∀ g, TimeMonotone g → zeroPath g = zeroPath f →
        ∀ τ ξ, ArrivesFromBelow g τ ξ → UniqueFrom g τ ξ] := by
  tfae_have 1 → 3 := by
    intro hZ g hg hgf τ ξ h
    have hZg : ZeroPathEqEssLimsup g := by rwa [ZeroPathEqEssLimsup, hgf]
    exact uniqueness_of_arrives hg hZg h
  tfae_have 3 → 2 := fun h g hg hgf τ ξ hpos ↦
    h g hg hgf τ ξ (ArrivesFromBelow.of_pos hg.continuous hpos)
  tfae_have 2 → 1 := by
    intro h x
    by_contra hx
    obtain ⟨g, τ, ξ, -, hg, hpos, hgf, hne⟩ := sharpness hf hx
    exact hne (h g hg hgf τ ξ hpos)
  tfae_finish

end TimeMonotoneODEs
