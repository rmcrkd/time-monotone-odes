/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Pólya's lemma

Non-decreasing functions which converge pointwise to a continuous limit on a compact interval
converge uniformly there: the limit varies little between the points of a fine grid, the functions
are eventually close to the limit on the grid, and monotonicity carries the bound to every point
in between.
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

/-- Pólya's lemma: functions non-decreasing on `[a, b]`, converging pointwise there to a limit
continuous on `[a, b]`, converge uniformly on `[a, b]`. -/
theorem tendstoUniformlyOn_Icc_of_monotoneOn {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ}
    {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hmono : ∀ᶠ i in l, MonotoneOn (g i) (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hpt : ∀ t ∈ Icc a b, Tendsto (fun i ↦ g i t) l (𝓝 (G t))) :
    TendstoUniformlyOn g G l (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  -- `G` is uniformly continuous on the compact interval: a mesh `δ` for `η / 3`.
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) (η / 3) (by positivity)
  -- A grid of `n + 1` points with step `h < δ`.
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  set h : ℝ := (b - a) / (n + 1) with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hn0.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]
    have : (b - a) < δ * n := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hn
    nlinarith
  let grid : Finset ℕ := Finset.range (n + 2)
  have hgrid : ∀ k ∈ grid, a + k * h ∈ Icc a b := by
    intro k hk
    have hk' : (k : ℝ) ≤ n + 1 := by
      have := Finset.mem_range.mp hk
      exact_mod_cast Nat.lt_succ_iff.mp this
    refine ⟨by nlinarith, ?_⟩
    have : (k : ℝ) * h ≤ (n + 1) * h := by gcongr
    have : (n + 1 : ℝ) * h = b - a := by rw [hh]; field_simp
    linarith
  -- Eventually the functions are within `η / 3` of the limit at every grid point.
  have hev : ∀ᶠ i in l, ∀ k ∈ grid, dist (G (a + k * h)) (g i (a + k * h)) < η / 3 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have := Metric.tendsto_nhds.mp (hpt _ (hgrid k hk)) (η / 3) (by positivity)
    exact this.mono fun i hi ↦ by rw [dist_comm]; exact hi
  filter_upwards [hev, hmono] with i hi hm
  intro t ht
  -- The grid points on either side of `t`.
  set k : ℕ := ⌊(t - a) / h⌋₊ with hk
  by_cases hpos : 0 < h
  · have hta : 0 ≤ (t - a) / h := div_nonneg (by linarith [ht.1]) hpos.le
    have hlo : a + k * h ≤ t := by
      have := Nat.floor_le hta
      rw [hk]; rw [le_div_iff₀ hpos] at this; linarith
    have hhi : t < a + (k + 1) * h := by
      have := Nat.lt_floor_add_one ((t - a) / h)
      rw [hk]; rw [div_lt_iff₀ hpos] at this; linarith
    have hkn : k ≤ n + 1 := by
      by_contra hcon
      push Not at hcon
      have : (n + 2 : ℝ) ≤ k := by exact_mod_cast hcon
      have : (n + 1 : ℝ) * h = b - a := by rw [hh]; field_simp
      nlinarith [ht.2]
    -- lower grid point `s₀ = a + k h ≤ t`, upper `s₁ = a + k₁ h ≥ t` with `k₁ = min (k+1) (n+1)`.
    set k₁ : ℕ := min (k + 1) (n + 1) with hk₁
    have hk₁n : k₁ ≤ n + 1 := min_le_right _ _
    have hs₁ : t ≤ a + k₁ * h := by
      rcases le_or_gt (k + 1) (n + 1) with hle | hlt
      · rw [hk₁, min_eq_left hle]; push_cast; exact hhi.le
      · rw [hk₁, min_eq_right hlt.le]
        have : (n + 1 : ℝ) * h = b - a := by rw [hh]; field_simp
        push_cast; linarith [ht.2]
    have hk₁k : (k₁ : ℝ) ≤ k + 1 := by exact_mod_cast min_le_left _ _
    have hmem₀ : k ∈ grid := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkn)
    have hmem₁ : k₁ ∈ grid := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk₁n)
    have hg₀ := hi k hmem₀
    have hg₁ := hi k₁ hmem₁
    have hG₀ : dist (G (a + k * h)) (G t) < η / 3 := by
      apply hunif _ (hgrid k hmem₀) _ ht
      rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith
    have hG₁ : dist (G (a + k₁ * h)) (G t) < η / 3 := by
      apply hunif _ (hgrid k₁ hmem₁) _ ht
      rw [Real.dist_eq, abs_lt]
      constructor
      · nlinarith
      · nlinarith
    have hm₀ : g i (a + k * h) ≤ g i t := hm (hgrid k hmem₀) ht hlo
    have hm₁ : g i t ≤ g i (a + k₁ * h) := hm ht (hgrid k₁ hmem₁) hs₁
    rw [Real.dist_eq] at hg₀ hg₁ hG₀ hG₁ ⊢
    rw [abs_lt] at hg₀ hg₁ hG₀ hG₁ ⊢
    constructor <;> linarith
  · -- `h = 0`, so `a = b` and `t = a` is a grid point.
    have hh0' : h = 0 := le_antisymm (not_lt.mp hpos) hh0
    have hab' : b = a := by
      have : (n + 1 : ℝ) * h = b - a := by rw [hh]; field_simp
      rw [hh0'] at this; linarith
    have hta : t = a := le_antisymm (hab' ▸ ht.2) ht.1
    have := hi 0 (Finset.mem_range.mpr (by omega))
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    rw [hta]; linarith

end TimeMonotoneODEs
