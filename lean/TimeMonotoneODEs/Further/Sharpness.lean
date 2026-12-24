/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.Existence
public import TimeMonotoneODEs.Further.Sharpness.BlockedBelow
public import TimeMonotoneODEs.Further.Sharpness.BlockedLevel
public import TimeMonotoneODEs.Further.Starts

/-!
# Sharpness of (Z) and (P)

Result 1 assumes (Z), and `uniqueness_of_blocked`, for all starts, (Z) and (P). They read the field
`f` only through its zero path. Neither can be weakened: where one fails, some time-monotone field
with the same zero path has two different solutions from one start.

## Main statements

* `sharpness`: if (Z) fails at a level `x`, there are two solutions from a start below `x` at which
  the field is positive, so that (P) holds there. One of the solutions leaves the bounds.
* `sharpness_start`: if (P) fails at a start, there are two solutions from that start.
* `zeroPath_eq_essLimsup_tfae`: (Z) at every level is equivalent to uniqueness, for every
  time-monotone field with the given zero path, from each start where the field is positive; and
  from each start where a solution arrives from below.

## Implementation notes

There are two constructions. In `Sharpness/BlockedLevel.lean`, a level is blocked while almost
every level near it is open; one solution waits at the level, and another crosses it. This covers
`sharpness`, and `sharpness_start` where the start is not blocked above. In
`Sharpness/BlockedBelow.lean`, the start is not blocked below, and one solution falls from it.

## References

* `maths/2-uniqueness.md`; `maths/c-other-starts.md`; `maths/b-ess-lim-sup.md`, Proposition 2
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Sharpness of (Z) (`maths/2-uniqueness.md`): if (Z) fails at a level `x`, some time-monotone
field with the same zero path has two different solutions from a start below `x` at which it is
positive, so that the start is past the zero path and (P) holds; one of them leaves the bounds. -/
theorem sharpness (hf : TimeMonotone f) {x : ℝ} (hx : zeroPath f x ≠ essLimsup (zeroPath f) x) :
    ∃ (g : ℝ → ℝ → ℝ) (τ ξ : ℝ), ξ < x ∧ TimeMonotone g ∧ 0 < g τ ξ ∧
      zeroPath g = zeroPath f ∧ ∃ (T : ℝ) (φ₁ φ₂ : ℝ → ℝ), IsSolution g τ ξ T φ₁ ∧
        IsSolution g τ ξ T φ₂ ∧ ¬ WithinBounds g τ ξ T φ₁ ∧ ¬ EqOn φ₁ φ₂ (Ico τ T) := by
  have hlt : essLimsup (zeroPath f) x < zeroPath f x :=
    (essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x).lt_of_ne hx.symm
  -- times `σ < τ < T < ζ x`, with `σ` above the essential upper limit
  obtain ⟨σ, hσ, hσx⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨T, hσT, hTx⟩ := EReal.lt_iff_exists_real_btwn.mp hσx
  obtain ⟨τ, hστ, hτT⟩ := exists_between (EReal.coe_lt_coe_iff.mp hσT)
  have hxT : f T x ≤ 0 := (le_zeroPath_iff hf).mp hTx.le
  -- near `x`, almost every level is open at the time `σ`
  have hev : ∀ᶠ y in 𝓝[≠] x ⊓ ae volume, 0 < f σ y :=
    (eventually_lt_of_limsup_lt hσ).mono fun y hy ↦ (zeroPath_lt_iff hf).mp hy
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff.mp hev
  obtain ⟨ε, hε, hball⟩ := mem_nhdsWithin_iff.mp hU
  have hnull : volume {y | y ∈ Icc (x - ε / 2) (x + ε / 2) ∧ f σ y ≤ 0} = 0 := by
    refine measure_mono_null (fun y hy ↦ or_iff_not_imp_left.mpr fun hyx hyV ↦ ?_)
      (measure_union_null (measure_singleton x) (mem_ae_iff.mp hV))
    have hyU : y ∈ U := hball ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1.1, hy.1.2], hyx⟩
    exact hy.2.not_gt (show y ∈ {y | 0 < f σ y} from hUV ▸ ⟨hyU, hyV⟩)
  obtain ⟨g, hg, hgf, δ, hδ, hsol⟩ := exists_two_solutions_of_blocked_level hf
    (hστ.trans hτT) hτT hxT (by linarith) (by linarith) hnull
  -- an open level `ξ` just below `x`
  obtain ⟨ξ, hξ, hξσ⟩ : ∃ ξ ∈ Ioo (max (x - ε / 2) (x - δ)) x, 0 < f σ ξ := by
    by_contra hcon
    push Not at hcon
    have hle : volume (Ioo (max (x - ε / 2) (x - δ)) x) ≤ 0 := hnull ▸ measure_mono fun y hy ↦
      ⟨⟨(le_max_left _ _).trans hy.1.le, by linarith [hy.2]⟩, hcon y hy⟩
    rw [Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, sub_nonpos] at hle
    exact hle.not_gt (max_lt (by linarith) (by linarith))
  obtain ⟨φ₁, φ₂, h₁, h₂, t, ht, hle, hlt'⟩ := hsol ξ
    ⟨(le_max_left _ _).trans hξ.1.le, hξ.2.le⟩ ((le_max_right _ _).trans_lt hξ.1)
  refine ⟨g, τ, ξ, hξ.2, hg, ?_, hgf, T, φ₁, φ₂, h₁, h₂, fun hw ↦ ?_,
    fun heq ↦ (hle.trans_lt hlt').ne (heq ht).symm⟩
  · rw [← zeroPath_lt_iff hg, hgf, zeroPath_lt_iff hf]
    exact hξσ.trans_le (hf.mono ξ hστ.le)
  · -- `φ₁` is above the zero level `x` at the time `t`
    refine (coe_le_barrier_iff.mp (hw t ht).2 x ⟨hξ.2.le, ?_⟩).not_gt hlt'
    rw [← le_zeroPath_iff hg, hgf, le_zeroPath_iff hf]
    exact (hf.mono x ht.2.le).trans hxT

/-- Sharpness of (P) (`maths/c-other-starts.md`): if (P) fails at a start, some time-monotone field
with the same zero path has two different solutions from that start. -/
theorem sharpness_start (hf : TimeMonotone f) (hP : ¬ BlockedBelowAbove f τ ξ) :
    ∃ g : ℝ → ℝ → ℝ, TimeMonotone g ∧ zeroPath g = zeroPath f ∧ ∃ (T : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsSolution g τ ξ T φ₁ ∧ IsSolution g τ ξ T φ₂ ∧ ¬ EqOn φ₁ φ₂ (Ico τ T) := by
  by_cases hbelow : ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s)
  · -- not blocked above: almost every level just above `ξ` is open at a time `s < ζ ξ`
    obtain ⟨hτ, s, hs, ε, hε, hnull⟩ : (τ : EReal) < zeroPath f ξ ∧ ∃ s : ℝ,
        (s : EReal) < zeroPath f ξ ∧ ∃ ε > 0,
          volume {y | y ∈ Ioo ξ (ξ + ε) ∧ f s y ≤ 0} = 0 := by
      by_contra hcon
      push Not at hcon
      exact hP ⟨hbelow, fun hτ s hs ε hε ↦ pos_iff_ne_zero.mpr (hcon hτ s hs ε hε)⟩
    obtain ⟨T, hT, hTξ⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hs hτ)
    obtain ⟨g, hg, hgf, δ, hδ, hsol⟩ := exists_two_solutions_of_blocked_level hf
      (EReal.coe_lt_coe_iff.mp ((le_max_left _ _).trans_lt hT))
      (EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hT))
      ((le_zeroPath_iff hf).mp hTξ.le) le_rfl (show ξ < ξ + ε / 2 by linarith)
      (measure_mono_null (fun y hy ↦ (eq_or_lt_of_le hy.1.1).imp Eq.symm fun h ↦
        ⟨⟨h, by linarith [hy.1.2]⟩, hy.2⟩) (measure_union_null (measure_singleton ξ) hnull))
    obtain ⟨φ₁, φ₂, h₁, h₂, t, ht, hle, hlt⟩ := hsol ξ ⟨le_rfl, le_rfl⟩ (by linarith)
    exact ⟨g, hg, hgf, T, φ₁, φ₂, h₁, h₂, fun heq ↦ (hle.trans_lt hlt).ne (heq ht).symm⟩
  · obtain ⟨g, hg, hgf, T, hT, φ₁, φ₂, h₁, h₂, hlt⟩ :=
      exists_two_solutions_of_not_blocked_below hf hbelow
    obtain ⟨t, ht⟩ := exists_between hT
    exact ⟨g, hg, hgf, T, φ₁, φ₂, h₁, h₂, fun heq ↦
      ((hlt t ht).1.trans_le (hlt t ht).2).ne (heq (Ioo_subset_Ico_self ht))⟩

/-- **(Z) is the condition for uniqueness.** For the zero path of a time-monotone field, (Z) at
every level is equivalent to uniqueness, for every time-monotone field with this zero path, from
each start where the field is positive; and from each start where a solution arrives from below. -/
theorem zeroPath_eq_essLimsup_tfae (hf : TimeMonotone f) : List.TFAE
    [∀ x, zeroPath f x = essLimsup (zeroPath f) x,
      ∀ g, TimeMonotone g → zeroPath g = zeroPath f → ∀ τ ξ, 0 < g τ ξ → UniqueFrom g τ ξ,
      ∀ g, TimeMonotone g → zeroPath g = zeroPath f →
        ∀ τ ξ, ArrivesFromBelow g τ ξ → UniqueFrom g τ ξ] := by
  tfae_have 1 → 3 := by
    rintro hZ g hg hgf τ _ ⟨t₀, x₀, T, φ, hφ, hτ, hx₀, rfl⟩ T₁ T₂ φ₁ φ₂ h₁ h₂
    exact (uniqueness_of_arrives hg (hgf ▸ hZ) hφ hτ hx₀ h₁ h₂).1
  tfae_have 3 → 2 := fun h g hg hgf τ ξ hpos ↦
    h g hg hgf τ ξ (ArrivesFromBelow.of_pos hg.continuous hpos)
  tfae_have 2 → 1 := by
    intro h x
    by_contra hx
    obtain ⟨g, τ, ξ, -, hg, hpos, hgf, T, φ₁, φ₂, h₁, h₂, -, hne⟩ := sharpness hf hx
    exact hne (by simpa using h g hg hgf τ ξ hpos h₁ h₂)
  tfae_finish

end TimeMonotoneODEs
