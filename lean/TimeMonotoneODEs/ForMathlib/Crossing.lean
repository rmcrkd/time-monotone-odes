/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Crossings of continuous functions

General facts about where a continuous function on `[a, b]` first or last crosses a level, and
about a function with a negative derivative from the left. They are not specific to this work.
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

/-- A continuous function on `[a, b]` which is non-negative at `a` and negative at `b` has a
zero `r < b` after which it is negative at points arbitrarily close to `r`. -/
theorem exists_first_crossing {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : 0 ≤ g a) (hb : g b < 0) (hab : a ≤ b) :
    ∃ r ∈ Ico a b, g r = 0 ∧ ∀ δ > 0, ∃ t ∈ Ioc r b, t < r + δ ∧ g t < 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ (t ∈ Icc a b ∧ g t < 0) :=
    ⟨{t | t ∈ Icc a b ∧ g t < 0}, fun t ↦ Iff.rfl⟩
  have hSne : S.Nonempty := ⟨b, (hS b).mpr ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht ↦ ((hS t).mp ht).1.1⟩
  have hra : a ≤ sInf S := le_csInf hSne fun t ht ↦ ((hS t).mp ht).1.1
  have hrb : sInf S ≤ b := csInf_le hSbdd ((hS b).mpr ⟨⟨hab, le_rfl⟩, hb⟩)
  -- `g ≤ 0` at the infimum, a limit of points where `g < 0`
  have h1 : g (sInf S) ≤ 0 := by
    have hcl : IsClosed (Icc a b ∩ g ⁻¹' Iic 0) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : S ⊆ Icc a b ∩ g ⁻¹' Iic 0 := fun t ht ↦
      ⟨((hS t).mp ht).1, le_of_lt ((hS t).mp ht).2⟩
    exact (closure_minimal hsub hcl (csInf_mem_closure hSne hSbdd)).2
  -- `0 ≤ g` at the infimum, since `0 ≤ g` before it
  have h2 : 0 ≤ g (sInf S) := by
    rcases eq_or_lt_of_le hra with h | h
    · rw [← h]; exact ha
    · have hcl : IsClosed (Icc a b ∩ g ⁻¹' Ici 0) :=
        hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hsub : Ico a (sInf S) ⊆ Icc a b ∩ g ⁻¹' Ici 0 := by
        intro t ht
        refine ⟨⟨ht.1, ht.2.le.trans hrb⟩, ?_⟩
        by_contra hneg
        have htS : t ∈ S := (hS t).mpr ⟨⟨ht.1, ht.2.le.trans hrb⟩, not_le.mp hneg⟩
        exact absurd (csInf_le hSbdd htS) (not_le.mpr ht.2)
      have hmem : sInf S ∈ closure (Ico a (sInf S)) := by
        rw [closure_Ico h.ne]; exact ⟨hra, le_rfl⟩
      exact (closure_minimal hsub hcl hmem).2
  have h0 : g (sInf S) = 0 := le_antisymm h1 h2
  have hrltb : sInf S < b := lt_of_le_of_ne hrb (fun h ↦ by rw [h] at h0; linarith)
  refine ⟨sInf S, ⟨hra, hrltb⟩, h0, fun δ hδ ↦ ?_⟩
  obtain ⟨t, ht, htδ⟩ := exists_lt_of_csInf_lt hSne (show sInf S < sInf S + δ by linarith)
  have hgt : g t < 0 := ((hS t).mp ht).2
  have hlt : sInf S < t :=
    lt_of_le_of_ne (csInf_le hSbdd ht) (fun h ↦ by rw [h] at h0; linarith)
  exact ⟨t, ⟨hlt, ((hS t).mp ht).1.2⟩, htδ, hgt⟩


/-- A continuous function on `[a, b]` which is non-negative at `a` and negative at `b` has a
last zero `r < b`, after which it is negative. -/
theorem exists_last_crossing {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : 0 ≤ g a) (hb : g b < 0) (hab : a ≤ b) :
    ∃ r ∈ Ico a b, g r = 0 ∧ ∀ t ∈ Ioc r b, g t < 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ (t ∈ Icc a b ∧ 0 ≤ g t) :=
    ⟨{t | t ∈ Icc a b ∧ 0 ≤ g t}, fun t ↦ Iff.rfl⟩
  have hSne : S.Nonempty := ⟨a, (hS a).mpr ⟨⟨le_rfl, hab⟩, ha⟩⟩
  have hSbdd : BddAbove S := ⟨b, fun t ht ↦ ((hS t).mp ht).1.2⟩
  have hScl : IsClosed S := by
    have h : S = Icc a b ∩ g ⁻¹' Ici 0 := by ext t; exact hS t
    rw [h]; exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hrS : sSup S ∈ S := hScl.csSup_mem hSne hSbdd
  have hrI : sSup S ∈ Icc a b := ((hS _).mp hrS).1
  have h2 : 0 ≤ g (sSup S) := ((hS _).mp hrS).2
  have hrb : sSup S < b := lt_of_le_of_ne hrI.2 (fun h ↦ by rw [h] at h2; linarith)
  have hafter : ∀ t ∈ Ioc (sSup S) b, g t < 0 := by
    intro t ht
    by_contra hneg
    have htS : t ∈ S := (hS t).mpr ⟨⟨hrI.1.trans ht.1.le, ht.2⟩, not_lt.mp hneg⟩
    exact absurd (le_csSup hSbdd htS) (not_le.mpr ht.1)
  have h1 : g (sSup S) ≤ 0 := by
    have hcl : IsClosed (Icc a b ∩ g ⁻¹' Iic 0) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ioc (sSup S) b ⊆ Icc a b ∩ g ⁻¹' Iic 0 := fun t ht ↦
      ⟨⟨hrI.1.trans ht.1.le, ht.2⟩, (hafter t ht).le⟩
    have hmem : sSup S ∈ closure (Ioc (sSup S) b) := by
      rw [closure_Ioc hrb.ne]; exact ⟨le_rfl, hrb.le⟩
    exact (closure_minimal hsub hcl hmem).2
  exact ⟨sSup S, ⟨hrI.1, hrb⟩, le_antisymm h1 h2, hafter⟩

/-- A function with a negative derivative from the left at `u` exceeds its value at `u` just
before `u`. -/
theorem gt_left_of_deriv_neg {g : ℝ → ℝ} {d a u : ℝ} (hg : HasDerivWithinAt g d (Icc a u) u)
    (hd : d < 0) : ∃ ε > 0, ∀ t ∈ Ico a u, u - ε < t → g u < g t := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hd)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  refine ⟨ε, hε, fun t ht htε ↦ ?_⟩
  have hmem : t ∈ Metric.ball u ε ∩ (Icc a u \ {u}) := by
    refine ⟨?_, ⟨⟨ht.1, ht.2.le⟩, ne_of_lt ht.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith [ht.2]⟩
  have hneg : slope g u t < 0 := hball hmem
  rw [slope_def_field] at hneg
  have hnum := mul_pos_of_neg_of_neg hneg (sub_neg.mpr ht.2)
  rw [div_mul_cancel₀ _ (sub_neg.mpr ht.2).ne] at hnum
  linarith

/-- A function with derivative `d` from the right at `a`, within `[a, b)`, stays above the line of
any smaller slope `k` through `(a, g a)`, just after `a`. -/
theorem gt_right_of_deriv_gt {g : ℝ → ℝ} {d k a b : ℝ} (hg : HasDerivWithinAt g d (Ico a b) a)
    (hk : k < d) (hab : a < b) : ∃ η > 0, ∀ t ∈ Ioo a (a + η), g a + k * (t - a) < g t := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hk)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  refine ⟨min ε (b - a), lt_min hε (by linarith), fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.ball a ε ∩ (Ico a b \ {a}) := by
    refine ⟨?_, ⟨⟨ht.1.le, by linarith [ht.2, min_le_right ε (b - a)]⟩, ne_of_gt ht.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left ε (b - a)]
  have hlt : k < slope g a t := hball hmem
  rw [slope_def_field, lt_div_iff₀ (by linarith [ht.1])] at hlt
  linarith

/-- A continuous function on `[a, b]` which is below `z` at `a` and not below it at `b` first
reaches `z` at a time `u > a`, before which it stays below `z`. -/
theorem exists_first_reach {g : ℝ → ℝ} {a b z : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : g a < z) (hb : z ≤ g b) (hab : a ≤ b) :
    ∃ u ∈ Ioc a b, g u = z ∧ ∀ t ∈ Icc a u, g t ≤ z := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ (t ∈ Icc a b ∧ z ≤ g t) :=
    ⟨{t | t ∈ Icc a b ∧ z ≤ g t}, fun t ↦ Iff.rfl⟩
  have hSne : S.Nonempty := ⟨b, (hS b).mpr ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht ↦ ((hS t).mp ht).1.1⟩
  have hScl : IsClosed S := by
    have h : S = Icc a b ∩ g ⁻¹' Ici z := by ext t; exact hS t
    rw [h]; exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have huS : sInf S ∈ S := hScl.csInf_mem hSne hSbdd
  have huI : sInf S ∈ Icc a b := ((hS _).mp huS).1
  have hzu : z ≤ g (sInf S) := ((hS _).mp huS).2
  have hau : a < sInf S := lt_of_le_of_ne huI.1 (fun h ↦ by rw [← h] at hzu; linarith)
  have hbefore : ∀ t ∈ Ico a (sInf S), g t < z := by
    intro t ht
    by_contra hneg
    have htS : t ∈ S := (hS t).mpr ⟨⟨ht.1, ht.2.le.trans huI.2⟩, not_lt.mp hneg⟩
    exact absurd (csInf_le hSbdd htS) (not_le.mpr ht.2)
  -- `g ≤ z` at the infimum, a limit of points where `g < z`
  have hle : g (sInf S) ≤ z := by
    have hcl : IsClosed (Icc a b ∩ g ⁻¹' Iic z) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico a (sInf S) ⊆ Icc a b ∩ g ⁻¹' Iic z := fun t ht ↦
      ⟨⟨ht.1, ht.2.le.trans huI.2⟩, (hbefore t ht).le⟩
    have hmem : sInf S ∈ closure (Ico a (sInf S)) := by
      rw [closure_Ico hau.ne]; exact ⟨hau.le, le_rfl⟩
    exact (closure_minimal hsub hcl hmem).2
  refine ⟨sInf S, ⟨hau, huI.2⟩, le_antisymm hle hzu, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]; exact hle
  · exact (hbefore t ⟨ht.1, h⟩).le

end TimeMonotoneODEs
