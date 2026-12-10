/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# Solutions of the scaled equation

Facts about the solutions of `ε x' = f (t, x)` within the bounds: they are continuous and
non-decreasing, and below the barrier the field is bounded away from zero on a rectangle reaching
back in time (`exists_pos_lower_bound`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ} {T : ℝ}

/-- Below the barrier at time `t` the field is bounded away from zero on a rectangle
`[s, t] × [ξ, x]` with `s < t`. -/
theorem exists_pos_lower_bound (hf : TimeMonotone f) {t x : ℝ} (hτt : τ < t) (hξx : ξ ≤ x)
    (hx : x < barrier f ξ t) :
    ∃ s ∈ Ico τ t, ∃ c > 0, ∀ u ∈ Icc s t, ∀ y ∈ Icc ξ x, c ≤ f u y := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < f p.1 p.2} := isOpen_lt continuous_const hf.continuous
  have hsub : ({t} : Set ℝ) ×ˢ Icc ξ x ⊆ {p : ℝ × ℝ | 0 < f p.1 p.2} := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hu' : u = t := hu
    have hy' : y ∈ Icc ξ x := hy
    change 0 < f u y
    rw [hu']
    exact pos_of_lt_barrier hy'.1 (lt_of_le_of_lt hy'.2 hx)
  obtain ⟨U, V, hU, _, htU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU t (htU (mem_singleton t))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max τ (t - ρ / 2) := ⟨_, rfl⟩
  have hτs : τ ≤ s := by rw [hs]; exact le_max_left _ _
  have hρs : t - ρ / 2 ≤ s := by rw [hs]; exact le_max_right _ _
  have hst : s < t := by rw [hs]; exact max_lt hτt (by linarith)
  have hrect : Icc s t ×ˢ Icc ξ x ⊆ {p : ℝ × ℝ | 0 < f p.1 p.2} := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hu' : u ∈ Icc s t := hu
    have hy' : y ∈ Icc ξ x := hy
    apply hUV
    refine ⟨hball ?_, hKV hy'⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  have hcomp : IsCompact (Icc s t ×ˢ Icc ξ x) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc s t ×ˢ Icc ξ x).Nonempty := ⟨(t, ξ), ⟨hst.le, le_rfl⟩, ⟨le_rfl, hξx⟩⟩
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hf.continuous.continuousOn
  refine ⟨s, ⟨hτs, hst⟩, Function.uncurry f p, hrect hp, fun u hu y hy ↦ ?_⟩
  exact isMinOn_iff.mp hmin (u, y) ⟨hu, hy⟩

/-- A solution of `ε x' = f (t, x)` within the bounds is non-decreasing. -/
theorem monotoneOn_of_scaled (hf : TimeMonotone f) {T ε : ℝ}
    (hε : 0 < ε) {ψ : ℝ → ℝ} (hψ : IsSolution (fun t x ↦ f t x / ε) τ ξ T ψ)
    (hW : WithinBounds f τ ξ T ψ) : MonotoneOn ψ (Ico τ T) :=
  by
  rcases lt_or_ge τ T with hT | hT
  · have h₀ : 0 ≤ f τ ξ := by
      have h := mul_nonneg (hψ.nonneg_start hT fun t ht ↦ (hW t ht).1) hε.le
      rwa [div_mul_cancel₀ _ hε.ne'] at h
    exact hψ.monotoneOn fun _ ht ↦ div_nonneg (nonneg_of_withinBounds hf h₀ hW ht) hε.le
  · rw [Ico_eq_empty (not_lt.mpr hT)]
    exact fun _ h ↦ h.elim

/-- A solution of `ε x' = f (t, x)` within the bounds is continuous and non-decreasing on the
horizon `[τ, T₀]`. -/
theorem scaled_continuousOn_monotoneOn (hf : TimeMonotone f) {T₀ ε : ℝ}
    (hε : 0 < ε) {ψ : ℝ → ℝ} (hψ : IsSolution (fun t x ↦ f t x / ε) τ ξ T ψ)
    (hW : WithinBounds f τ ξ T ψ) (hT₀ : T₀ ∈ Ico τ T) :
    ContinuousOn ψ (Icc τ T₀) ∧ MonotoneOn ψ (Icc τ T₀) := by
  have hsub : Icc τ T₀ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hT₀.2⟩
  exact ⟨fun t ht ↦ ((hψ.deriv t (hsub ht)).continuousWithinAt).mono hsub,
    (monotoneOn_of_scaled hf hε hψ hW).mono hsub⟩

end TimeMonotoneODEs
