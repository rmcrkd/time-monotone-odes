/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Uniqueness

/-!
# Solutions are non-decreasing

A solution that stays at or above its start is non-decreasing (`IsSolution.monotoneOn_of_ge`). So
every solution is, from a start where the field is positive (`IsSolution.monotoneOn_of_pos`), and
from a start where a solution arrives from below (`IsSolution.monotoneOn_of_arrives`). (Z) plays no
part: solutions may not be unique.

## References

* `maths/2-uniqueness.md`
-/

@[expose] public section

open Set

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T : ℝ} {φ : ℝ → ℝ}

/-- A solution that stays at or above its start is non-decreasing: the field was not negative when
the solution first came to a level, and so it is not negative there later. -/
theorem IsSolution.monotoneOn_of_ge (hf : TimeMonotone f) (hφ : IsSolution f τ ξ T φ)
    (hge : ∀ t ∈ Ico τ T, ξ ≤ φ t) : MonotoneOn φ (Ico τ T) := by
  refine hφ.monotoneOn fun t ht ↦ ?_
  rcases (hge t ht).eq_or_lt with h | h
  · exact h ▸ (hφ.nonneg_start (ht.1.trans_lt ht.2) hge).trans (hf.mono ξ ht.1)
  have hsub : Icc τ t ⊆ Ico τ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨u, hu, hφu, hbelow⟩ :=
    exists_first_reach (hφ.continuousOn.mono hsub) (hφ.init.trans_lt h) le_rfl ht.1
  exact (nonneg_of_arrives_from_below hφ (hsub (Ioc_subset_Icc_self hu)) le_rfl hu.1 hφu
    hbelow).trans (hf.mono _ hu.2)

/-- From a start where the field is positive, every solution is non-decreasing. -/
theorem IsSolution.monotoneOn_of_pos (hf : TimeMonotone f) (h : 0 < f τ ξ)
    (hφ : IsSolution f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  hφ.monotoneOn_of_ge hf fun _ ht ↦ hφ.ge_start_of_pos hf h ht

/-- From a start where a solution arrives from below, every solution is non-decreasing. -/
theorem IsSolution.monotoneOn_of_arrives (hf : TimeMonotone f) (h : ArrivesFromBelow f τ ξ)
    (hφ : IsSolution f τ ξ T φ) : MonotoneOn φ (Ico τ T) := by
  obtain ⟨s, hs, T', hT', ψ, hψ, rfl, hpos⟩ := h.exists_pos
  obtain ⟨χ, hχ, e⟩ := hψ.join ⟨hs.le, hT'⟩ hφ
  exact ((hχ.monotoneOn_of_pos hf hpos).mono (Ico_subset_Ico_left hs.le)).congr e

end TimeMonotoneODEs
