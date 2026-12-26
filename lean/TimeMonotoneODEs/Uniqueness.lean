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

Let `f` be time-monotone with (Z): the zero path equals its essential upper limit at every level.

## Main statements

* `uniqueness_of_pos`: from every start where the field is positive, two solutions agree wherever
  both are defined, and a solution is non-decreasing.
* `uniqueness_of_arrives`: the same from every start where a solution arrives from below.
* `uniqueness_of_ge`: the same for solutions that stay at or above the start, if the field is
  positive on the level of the start after `τ`. The field below the start plays no part.

## Implementation notes

The barrier need not be finite. The solutions are within the bounds
(`IsSolution.withinBounds_of_ge`, in `Uniqueness/WithinBounds.lean`), and two solutions within the
bounds agree (`eqOn_of_withinBounds`, in `Uniqueness/Comparison.lean`).

## References

* `maths/2-uniqueness.md`, Theorem 1
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T₁ T₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ}

/-- **Solutions that stay at or above the start.** Let (Z) hold above `ξ`, and let the field be
positive on the level `ξ` after `τ`. Then two solutions that stay at or above `ξ` agree wherever
both are defined, and such a solution is non-decreasing. -/
theorem uniqueness_of_ge (hf : TimeMonotone f)
    (hZ : ∀ x > ξ, zeroPath f x = essLimsup (zeroPath f) x) (hξ : ∀ t > τ, 0 < f t ξ)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (hge₁ : ∀ t ∈ Ico τ T₁, ξ ≤ φ₁ t)
    (h₂ : IsSolution f τ ξ T₂ φ₂) (hge₂ : ∀ t ∈ Ico τ T₂, ξ ≤ φ₂ t) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) ∧ MonotoneOn φ₁ (Ico τ T₁) := by
  have h₀ := hf.nonneg_of_forall_gt hξ
  have b₁ := h₁.withinBounds_of_ge hf hZ hξ hge₁
  exact ⟨eqOn_of_withinBounds hf h₀ h₁ b₁ h₂ (h₂.withinBounds_of_ge hf hZ hξ hge₂),
    monotoneOn_of_withinBounds hf h₀ h₁ b₁⟩

/-- **Result 1 where `f > 0`.** Under (Z), from every start where the field is positive, two
solutions agree wherever both are defined, and a solution is non-decreasing. -/
theorem uniqueness_of_pos (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f) (h : 0 < f τ ξ) :
    UniqueFrom f τ ξ ∧ ∀ ⦃T φ⦄, IsSolution f τ ξ T φ → MonotoneOn φ (Ico τ T) := by
  have key ⦃T₁ T₂ φ₁ φ₂⦄ (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :=
    uniqueness_of_ge hf (fun x _ ↦ hZ x) (fun _ ht ↦ h.trans_le (hf.mono ξ ht.le))
      h₁ (fun _ ht ↦ h₁.ge_start_of_pos hf h ht) h₂ (fun _ ht ↦ h₂.ge_start_of_pos hf h ht)
  exact ⟨fun _ _ _ _ h₁ h₂ ↦ (key h₁ h₂).1, fun _ _ hφ ↦ (key hφ hφ).2⟩

/-- **Result 1 where a solution arrives.** Under (Z), the same holds from every start where a
solution arrives from below. That solution passes a point where the field is positive, and every
solution from the start continues it from there. -/
theorem uniqueness_of_arrives (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f)
    (h : ArrivesFromBelow f τ ξ) :
    UniqueFrom f τ ξ ∧ ∀ ⦃T φ⦄, IsSolution f τ ξ T φ → MonotoneOn φ (Ico τ T) := by
  obtain ⟨t₀, x₀, T, φ, hφ, hτ, hx₀, rfl⟩ := h
  -- a time `s < τ` at which the field is positive along `φ`
  have hne : volume (Ioo x₀ (φ τ)) ≠ 0 := by simpa using hx₀
  obtain ⟨z, hz, s, hs, rfl, hpos⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    ((ae_restrict_iff' measurableSet_Ioo).mpr (hφ.ae_exists_pos ⟨hτ.1.le, hτ.2⟩))
  have hsτ : s < τ := hs.2.lt_of_ne fun h ↦ hz.2.ne (h ▸ rfl)
  have hφs : IsSolution f s (φ s) T φ := ⟨rfl, fun t ht ↦
    (hφ.deriv t ⟨hs.1.le.trans ht.1, ht.2⟩).mono (Ico_subset_Ico_left hs.1.le)⟩
  obtain ⟨huniq, hmono⟩ := uniqueness_of_pos hf hZ hpos
  refine ⟨fun T₁ T₂ φ₁ φ₂ h₁ h₂ t ht ↦ ?_, fun T₁ φ₁ h₁ ↦ ?_⟩
  · obtain ⟨χ₁, hχ₁, e₁⟩ := hφs.join ⟨hsτ.le, hτ.2⟩ h₁
    obtain ⟨χ₂, hχ₂, e₂⟩ := hφs.join ⟨hsτ.le, hτ.2⟩ h₂
    rw [← e₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
      ← e₂ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩]
    exact huniq hχ₁ hχ₂ ⟨hsτ.le.trans ht.1, ht.2⟩
  · obtain ⟨χ₁, hχ₁, e₁⟩ := hφs.join ⟨hsτ.le, hτ.2⟩ h₁
    exact ((hmono hχ₁).mono (Ico_subset_Ico_left hsτ.le)).congr e₁

end TimeMonotoneODEs
