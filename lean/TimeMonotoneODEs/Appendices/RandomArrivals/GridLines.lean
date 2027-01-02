/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.ParabolaTest
public import TimeMonotoneODEs.Appendices.Polygons

/-!
# Lower and upper polygons with corners on a grid of levels

For the field `v + κ (θ t - x) + σ w x` of the motivating example, with any continuous path `w`,
draw the lower and the upper polygons of `Polygons.lean` with their corners at the levels
`x₀ + n h`. Then the values of the field at the corners follow a recursion that reads only the
increments of `w` over the grid. There is no probability here; for a Brownian path, the recursion is
a Markov chain (`GridChain.lean`).

## Main definitions

* `gridValue A κ h r₀ s`: the recursion `r ↦ r + h (A / r - κ) + s n` from `r₀`.

## Main statements

* `exists_lt_gridValue`: if no solution arrives on the zero path at a level in `(x₀, x₀ + X]`, the
  values on the lower polygon stay above some `δ > 0`, on every fine grid.
* `exists_start_gridValue_le`: if a solution arrives on the zero path, the values on the upper
  polygon from some rational start fall below each `δ > 0`, on every fine grid.

## References

* `maths/appendices/e-arrival-test.md`, Proposition 5
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

/-- The recursion `r ↦ r + h (A / r - κ) + s n` from `r₀`. -/
noncomputable def gridValue (A κ h r₀ : ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => r₀
  | n + 1 => gridValue A κ h r₀ s n + h * (A / gridValue A κ h r₀ s n - κ) + s n

/-- The increments of `σ w` over the grid of levels `x₀ + n h`. -/
def gridIncrement (w : ℝ → ℝ) (σ x₀ h : ℝ) (n : ℕ) : ℝ :=
  σ * (w (x₀ + (n + 1 : ℕ) * h) - w (x₀ + n * h))

variable {v κ θ σ : ℝ} {w : ℝ → ℝ} {k q x₀ X r₀ t₀ δ : ℝ}

/-- The corners of the lines of slope `k f` from `(t₀, x₀)`, at the levels `x₀ + n h`, where
`R n` is the value of the field at the corner `n`. -/
noncomputable def gridCorner (k h t₀ x₀ : ℝ) (R : ℕ → ℝ) (n : ℕ) : ℝ × ℝ :=
  (t₀ + ∑ i ∈ Finset.range n, h / (k * R i), x₀ + n * h)

/-- The recursion gives the values of the field at the corners. -/
theorem field_gridCorner (h : ℝ) (h₀ : v + κ * (θ * t₀ - x₀) + σ * w x₀ = r₀) (n : ℕ) :
    v + κ * (θ * (gridCorner k h t₀ x₀
        (gridValue (κ * θ / k) κ h r₀ (gridIncrement w σ x₀ h)) n).1 - (x₀ + n * h)) +
      σ * w (x₀ + n * h) = gridValue (κ * θ / k) κ h r₀ (gridIncrement w σ x₀ h) n := by
  induction n with
  | zero => simpa [gridCorner, gridValue] using h₀
  | succ n ih =>
    rw [gridValue, ← sub_eq_zero]
    simp only [gridCorner, Finset.sum_range_succ, gridIncrement] at ih ⊢
    have : κ * (θ * (h / (k * gridValue (κ * θ / k) κ h r₀ (gridIncrement w σ x₀ h) n))) =
        h * (κ * θ / k / gridValue (κ * θ / k) κ h r₀ (gridIncrement w σ x₀ h) n) := by
      rw [div_div]
      ring
    push_cast at ih ⊢
    linear_combination ih + this

/-- On a fine grid, each line that starts where the field is at least `δ` is one of a lower
polygon, or of an upper one. -/
theorem eventually_isLine (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hk : 0 < k)
    (hq : 1 < q) (hX : 0 < X) (hδ : 0 < δ) (h₀ : v + κ * (θ * t₀ - x₀) + σ * w x₀ = r₀) :
    ∀ᶠ m : ℕ in atTop, ∀ R, R = gridValue (κ * θ / k) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) →
      ∀ n < m, δ ≤ R n → IsLine (fun t x ↦ v + κ * (θ * t - x) + σ * w x) q k
        (gridCorner k (X / m) t₀ x₀ R n) (gridCorner k (X / m) t₀ x₀ R (n + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - q⁻¹) * δ := ⟨_, rfl⟩
  have hc₀ : 0 < c := hc ▸ mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)) hδ
  -- the path varies little over one step
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := x₀) (b := x₀ + X)).uniformContinuousOn_of_continuous hw.continuousOn)
    (c / (2 * σ)) (by positivity)
  have hlim : Tendsto (fun m : ℕ ↦ X / m) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat X
  have hlim' : Tendsto (fun m : ℕ ↦ X / m * (κ * θ / (k * δ) + κ)) atTop (𝓝 0) := by
    simpa using hlim.mul_const (κ * θ / (k * δ) + κ)
  filter_upwards [hlim.eventually (gt_mem_nhds hη), hlim'.eventually (gt_mem_nhds (half_pos hc₀)),
    eventually_gt_atTop 0] with m hm₁ hm₂ hm₀ R hR n hn hRn
  have hm : (0 : ℝ) < m := by exact_mod_cast hm₀
  obtain ⟨h, hh⟩ : ∃ h, h = X / m := ⟨_, rfl⟩
  rw [← hh] at hm₁ hm₂ hR ⊢
  have hh₀ : 0 < h := hh ▸ div_pos hX hm
  have hRn₀ : 0 < R n := hδ.trans_le hRn
  have hval : v + κ * (θ * (gridCorner k h t₀ x₀ R n).1 - (x₀ + n * h)) + σ * w (x₀ + n * h) =
      R n := hR ▸ field_gridCorner h h₀ n
  have hstep : (gridCorner k h t₀ x₀ R (n + 1)).1 = (gridCorner k h t₀ x₀ R n).1 +
      h / (k * R n) := by
    simp only [gridCorner, Finset.sum_range_succ]
    ring
  have htop : x₀ + n * h + h ≤ x₀ + X := by
    have : ((n : ℝ) + 1) * h ≤ m * h := by
      gcongr
      exact_mod_cast hn
    rw [hh, mul_div_cancel₀ _ hm.ne'] at this
    rw [hh]
    linarith
  have hlow : x₀ ≤ x₀ + n * h := by linarith [mul_nonneg n.cast_nonneg hh₀.le]
  refine ⟨by simpa only [gridCorner] using hval ▸ hRn₀, ?_, ?_, fun s hs ↦ ?_⟩
  · rw [hstep]
    linarith [div_pos hh₀ (mul_pos hk hRn₀)]
  · have hlev : v + κ * (θ * (gridCorner k h t₀ x₀ R n).1 - (gridCorner k h t₀ x₀ R n).2) +
      σ * w (gridCorner k h t₀ x₀ R n).2 = R n := hval
    rw [lineAt, hlev, hstep]
    simp only [gridCorner]
    push_cast
    field_simp
    ring
  · have hlev : v + κ * (θ * (gridCorner k h t₀ x₀ R n).1 - (gridCorner k h t₀ x₀ R n).2) +
      σ * w (gridCorner k h t₀ x₀ R n).2 = R n := hval
    rw [lineAt, hlev]
    rw [hstep] at hs
    obtain ⟨u, hu⟩ : ∃ u, u = s - (gridCorner k h t₀ x₀ R n).1 := ⟨_, rfl⟩
    have hu₀ : 0 ≤ u := by linarith [hs.1]
    have hu₁ : u ≤ h / (k * R n) := by linarith [hs.2]
    have hy₁ : k * R n * u ≤ h := by
      calc k * R n * u ≤ k * R n * (h / (k * R n)) := by gcongr
        _ = h := by field_simp
    have hy₀ : 0 ≤ k * R n * u := by positivity
    have hu₂ : u ≤ h / (k * δ) := hu₁.trans (by gcongr)
    have hsu : s = (gridCorner k h t₀ x₀ R n).1 + u := by linarith
    rw [← hu, hsu]
    simp only [gridCorner] at hval ⊢
    have hw' := hosc (x₀ + n * h + k * R n * u) ⟨by linarith, by linarith⟩ (x₀ + n * h)
      ⟨hlow, by linarith⟩ (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hy₀]
        exact hy₁.trans_lt hm₁)
    rw [Real.dist_eq, abs_lt] at hw'
    have hσw₁ := mul_lt_mul_of_pos_left hw'.1 hσ
    have hσw₂ := mul_lt_mul_of_pos_left hw'.2 hσ
    have hσc : σ * (c / (2 * σ)) = c / 2 := by field_simp
    have ht : κ * θ * u ≤ h * (κ * θ / (k * δ)) := by
      calc κ * θ * u ≤ κ * θ * (h / (k * δ)) := by gcongr
        _ = _ := by ring
    have ht₀ : 0 ≤ κ * θ * u := by positivity
    have hκy : κ * (k * R n * u) ≤ h * κ := by
      rw [mul_comm h]
      gcongr
    have hκy₀ : 0 ≤ κ * (k * R n * u) := by positivity
    have hcR : c ≤ (1 - q⁻¹) * R n := hc ▸
      mul_le_mul_of_nonneg_left hRn (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).le
    have hcR' : (1 - q⁻¹) * R n ≤ (q - 1) * R n := by
      refine mul_le_mul_of_nonneg_right ?_ hRn₀.le
      have : q * q⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith [sq_nonneg (q - 1), inv_pos.mpr (zero_lt_one.trans hq)]
    constructor
    · rw [div_eq_inv_mul]
      linarith
    · linarith

/-- Hold the field constant outside the levels `[x₀, x₀ + X]`. Then some solution from `(t₀, x₀)`
climbs to the level `x₀ + X`, as the field grows without bound in time. -/
theorem exists_climb (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hX : 0 < X) (t₀ : ℝ) :
    ∃ T > t₀, ∃ φ : ℝ → ℝ, φ t₀ = x₀ ∧ φ T = x₀ + X ∧ (∀ t ∈ Icc t₀ T, φ t ≤ x₀ + X) ∧
      ∀ T', ∀ t ∈ Icc t₀ T', HasDerivWithinAt φ ((fun t x ↦ v + κ * (θ * t - x) + σ * w x) t
        (max x₀ (min (φ t) (x₀ + X)))) (Icc t₀ T') t := by
  have hκθ := mul_pos hκ hθ
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ v + κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hf : TimeMonotone f := hfdef ▸ timeMonotone_pathField hw hκθ
  rw [← hfdef]
  have hX' : x₀ ≤ x₀ + X := by linarith
  obtain ⟨φ, hφ₀, hφ⟩ := exists_largest_solution
    (G := fun t y ↦ f t (max x₀ (min y (x₀ + X))))
    (hf.continuous.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, max x₀ (min p.2 (x₀ + X))))) t₀ x₀ fun T ↦ by
    obtain ⟨L, hL⟩ := ((isCompact_Icc (a := t₀) (b := T)).prod
      (isCompact_Icc (a := x₀) (b := x₀ + X))).exists_bound_of_continuousOn
        hf.continuous.continuousOn
    exact ⟨L, fun t ht y ↦ hL (t, max x₀ (min y (x₀ + X)))
      ⟨ht, le_max_left _ _, max_le hX' (min_le_right _ _)⟩⟩
  obtain ⟨T, hT, hφT⟩ : ∃ T ≥ t₀, x₀ + X ≤ φ T := by
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := x₀) (b := x₀ + X)).exists_bound_of_continuousOn
      (f := f t₀) (hf.continuous.comp (by fun_prop : Continuous fun y : ℝ ↦ (t₀, y))).continuousOn
    obtain ⟨S, hS⟩ : ∃ S, S = t₀ + (|L| + 1) / (κ * θ) := ⟨_, rfl⟩
    have hS₀ : t₀ ≤ S := by rw [hS]; linarith [div_pos (by positivity : 0 < |L| + 1) hκθ]
    have hlarge : ∀ t ≥ S, ∀ y ∈ Icc x₀ (x₀ + X), 1 ≤ f t y := fun t ht y hy ↦ by
      have h₁ := (abs_le.mp (hL y hy)).1
      have h₂ : f S y = f t₀ y + (|L| + 1) := by
        rw [hfdef, hS]
        field_simp
        ring
      linarith [hf.mono y ht, le_abs_self L]
    obtain ⟨T, hTdef⟩ : ∃ T, T = S + max 0 (x₀ + X - φ S) := ⟨_, rfl⟩
    have hST : S ≤ T := by rw [hTdef]; linarith [le_max_left 0 (x₀ + X - φ S)]
    refine ⟨T, hS₀.trans hST, ?_⟩
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (f := fun t ↦ φ t - t) (convex_Icc S T)
      (fun t ht ↦ (((hφ T).1 t ⟨hS₀.trans ht.1, ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_left hS₀)).sub continuousWithinAt_id)
      (fun t ht ↦ (((hφ T).1 t ⟨hS₀.trans (interior_subset ht).1, (interior_subset ht).2⟩).mono
        (interior_subset.trans (Icc_subset_Icc_left hS₀))).fun_sub (hasDerivWithinAt_id t _))
      fun t ht ↦ sub_nonneg.mpr (hlarge t (interior_subset ht).1 _
        ⟨le_max_left _ _, max_le hX' (min_le_right _ _)⟩)
    have := hmono (left_mem_Icc.mpr hST) (right_mem_Icc.mpr hST) hST
    simp only at this
    linarith [le_max_right 0 (x₀ + X - φ S)]
  have hcont : ∀ T', ContinuousOn φ (Icc t₀ T') := fun T' t ht ↦ ((hφ T').1 t ht).continuousWithinAt
  obtain ⟨T₁, hT₁, hφT₁, hle⟩ := exists_first_reach (hcont T)
    (show φ t₀ < x₀ + X by linarith) hφT hT
  exact ⟨T₁, hT₁.1, φ, hφ₀, hφT₁, hle, fun T' ↦ (hφ T').1⟩

/-- If no solution arrives on the zero path at a level in `(x₀, x₀ + X]`, then the solution from
`(t₀, x₀)` climbs through all these levels, and `f` on the lower polygon stays above some `δ > 0`,
on every fine grid. -/
theorem exists_lt_gridValue (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hq : 1 < q) (hX : 0 < X) (hr₀ : 0 < r₀)
    (hno : ∀ ξ ∈ Ioc x₀ (x₀ + X), ∀ τ, v + κ * (θ * τ - ξ) + σ * w ξ = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x) τ ξ) :
    ∃ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ n ≤ m,
      δ < gridValue (κ * θ * q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) n := by
  have hκθ := mul_pos hκ hθ
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ v + κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hf : TimeMonotone f := hfdef ▸ timeMonotone_pathField hw hκθ
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, v + κ * (θ * t₀ - x₀) + σ * w x₀ = r₀ :=
    ⟨(r₀ - v + κ * x₀ - σ * w x₀) / (κ * θ), by field_simp; ring⟩
  have hft₀ : f t₀ x₀ = r₀ := by rw [hfdef]; exact ht₀
  have hX' : x₀ ≤ x₀ + X := by linarith
  -- a solution for the field held constant outside the levels `[x₀, x₀ + X]`
  obtain ⟨T₁, hT₁, φ, hφ₀, hφT₁, hle, hφ⟩ :=
    exists_climb (v := v) (σ := σ) (x₀ := x₀) hw hκ hθ hX t₀
  rw [← hfdef] at hφ
  have hcont : ∀ T', ContinuousOn φ (Icc t₀ T') := fun T' t ht ↦ (hφ T' t ht).continuousWithinAt
  -- up to that time the field is positive on it: otherwise it arrives on the zero path
  have hpos : ∀ t ∈ Icc t₀ T₁, 0 < f t (max x₀ (min (φ t) (x₀ + X))) := by
    by_contra! hcon
    obtain ⟨t₁, ht₁, hneg⟩ := hcon
    have hgc : ContinuousOn (fun t ↦ -f t (max x₀ (min (φ t) (x₀ + X)))) (Icc t₀ t₁) :=
      (hf.continuous.comp_continuousOn (continuousOn_id.prodMk
        ((by fun_prop : Continuous fun y ↦ max x₀ (min y (x₀ + X))).comp_continuousOn
          (hcont t₁)))).neg
    have hstart : f t₀ (max x₀ (min (φ t₀) (x₀ + X))) = r₀ := by
      rw [hφ₀, min_eq_left hX', max_self, hft₀]
    obtain ⟨u, hu, hu₀, hbefore⟩ := exists_first_reach (z := 0) hgc (by simpa [hstart] using hr₀)
      (by simpa using hneg) ht₁.1
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ u) (hcont u)
      (fun t ht ↦ (hφ u t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ by simpa using hbefore t (interior_subset ht)
    have hge : ∀ t ∈ Icc t₀ u, x₀ ≤ φ t := fun t ht ↦
      hφ₀.ge.trans (hmono (left_mem_Icc.mpr hu.1.le) ht ht.1)
    have hclamp : ∀ t ∈ Icc t₀ u, max x₀ (min (φ t) (x₀ + X)) = φ t := fun t ht ↦ by
      rw [min_eq_left (hle t ⟨ht.1, ht.2.trans (hu.2.trans ht₁.2)⟩), max_eq_right (hge t ht)]
    have hφu : x₀ < φ u := by
      refine lt_of_le_of_ne (hge u (right_mem_Icc.mpr hu.1.le)) fun heq ↦ ?_
      have h₁ : f u x₀ = 0 := by
        rw [hclamp u (right_mem_Icc.mpr hu.1.le), ← heq] at hu₀
        linarith
      linarith [hf.mono x₀ hu.1.le]
    refine hno (φ u) ⟨hφu, hle u ⟨hu.1.le, hu.2.trans ht₁.2⟩⟩ u ?_ ?_
    · rw [hclamp u (right_mem_Icc.mpr hu.1.le), hfdef] at hu₀
      exact neg_eq_zero.mp hu₀
    · rw [← hfdef]
      exact (arrivesFromBelow_iff hf.continuous).mpr ⟨t₀, hu.1, φ, hφ₀.trans_lt hφu, rfl,
        fun t ht ↦ by simpa only [hclamp t ht] using hφ u t ht⟩
  have hsmono : StrictMonoOn φ (Icc t₀ T₁) := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc _ _) (hcont T₁) (fun t ht ↦ (hφ T₁ t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ hpos t (interior_subset ht)
  have hclamp : ∀ t ∈ Icc t₀ T₁, max x₀ (min (φ t) (x₀ + X)) = φ t := fun t ht ↦ by
    rw [min_eq_left (hle t ht), max_eq_right (hφ₀.ge.trans
      (hsmono.monotoneOn (left_mem_Icc.mpr hT₁.le) ht ht.1))]
  have hsol : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt φ (f t (φ t)) (Icc t₀ T₁) t := fun t ht ↦ by
    simpa only [hclamp t ht] using hφ T₁ t ht
  obtain ⟨t', ht', hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT₁.le)
    (hf.continuous.comp_continuousOn (continuousOn_id.prodMk (hcont T₁)))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = f t' (φ t') := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by simpa only [hδ, hclamp t' ht'] using hpos t' ht'
  have hmin' : ∀ t ∈ Icc t₀ T₁, δ ≤ f t (φ t) := fun t ht ↦ hδ ▸ hmin ht
  refine ⟨δ / 2, half_pos hδ₀, ?_⟩
  filter_upwards [eventually_isLine hw hκ hθ hσ (inv_pos.mpr (zero_lt_one.trans hq)) hq hX hδ₀ ht₀,
    eventually_gt_atTop 0] with m hm hm₀ n hn
  have hm₀' : (0 : ℝ) < m := by exact_mod_cast hm₀
  rw [div_inv_eq_mul] at hm
  obtain ⟨R, hR⟩ : ∃ R, R = gridValue (κ * θ * q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) :=
    ⟨_, rfl⟩
  rw [← hR]
  suffices ∀ i ≤ n, δ ≤ R i by linarith [this n le_rfl]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    -- the level of the corner `i` is taken by the solution, at an earlier time
    have hlev : x₀ + i * (X / m) ∈ Icc (φ t₀) (φ T₁) := by
      rw [hφ₀, hφT₁]
      have : (i : ℝ) * (X / m) ≤ m * (X / m) := by
        gcongr
        exact hi.trans hn
      rw [mul_div_cancel₀ _ hm₀'.ne'] at this
      constructor
      · linarith [(by positivity : 0 ≤ (i : ℝ) * (X / m))]
      · linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hT₁.le (hcont T₁) hlev
    obtain ⟨p, hp⟩ : ∃ p, p = gridCorner q⁻¹ (X / m) t₀ x₀ R := ⟨_, rfl⟩
    have hline : ∀ j < i, IsLine f q q⁻¹ (p j) (p (j + 1)) := fun j hj ↦ by
      rw [hp, hfdef]
      exact hm R hR j (by lia) (ih j hj (by lia))
    have hp₀ : p 0 = (t₀, x₀) := by simp [hp, gridCorner]
    have hle' := (lowerPolygon_le (T := T₁) hf hq hline (by rw [hp₀]; exact hφ₀.ge)
      (by rw [hp₀]; exact hsol)).1 i le_rfl
    have hts : t ≤ (p i).1 := by
      by_contra hlt
      have hlt := not_le.mp hlt
      rw [hp₀] at hle'
      have h₁ := hle'.2 (hlt.le.trans ht.2)
      have h₂ := hsmono ⟨hle'.1, hlt.le.trans ht.2⟩ ht hlt
      have h₃ : (p i).2 = x₀ + i * (X / m) := by rw [hp, gridCorner]
      linarith
    have hval := field_gridCorner (k := q⁻¹) (X / m) ht₀ i
    rw [div_inv_eq_mul, ← hR, ← hp] at hval
    have h₁ : f (p i).1 (x₀ + i * (X / m)) = R i := by rw [hfdef]; exact hval
    calc δ ≤ f t (φ t) := hmin' t ht
      _ = f t (x₀ + i * (X / m)) := by rw [hφt]
      _ ≤ R i := h₁ ▸ hf.mono _ hts

/-- If a solution arrives on the zero path at the level `ξ > 0`, then for some rational start
`(x₀, r₀)`, with `0 ≤ x₀ < ξ` and `r₀ > 0`, the values on the upper polygon fall below each `δ > 0`
by any level `x₀ + X ≥ ξ`, on every fine grid. -/
theorem exists_start_gridValue_le (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    {τ ξ : ℝ} (hξ : 0 < ξ) (hτ : v + κ * (θ * τ - ξ) + σ * w ξ = 0)
    (h : ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x) τ ξ) :
    ∃ x₀ r₀ : ℚ, 0 ≤ x₀ ∧ x₀ < ξ ∧ 0 < r₀ ∧ ∀ X ≥ ξ - x₀, ∀ δ > 0, ∀ q > 1, ∀ᶠ m : ℕ in atTop,
      ∃ n ≤ m, gridValue (κ * θ / q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) n ≤ δ := by
  have hκθ := mul_pos hκ hθ
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ v + κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hf : TimeMonotone f := hfdef ▸ timeMonotone_pathField hw hκθ
  have hfτ : f τ ξ = 0 := by rw [hfdef]; exact hτ
  rw [← hfdef] at h
  obtain ⟨t₀, ht₀, φ, hφ₀, hφτ, hφ⟩ := (arrivesFromBelow_iff hf.continuous).mp h
  have hcont : ContinuousOn φ (Icc t₀ τ) := fun t ht ↦ (hφ t ht).continuousWithinAt
  -- `T` is the first time at the level `ξ`
  obtain ⟨T, hT, hφT, hle⟩ := exists_first_reach hcont hφ₀ hφτ.ge ht₀.le
  have hfT : f T ξ ≤ 0 := hfτ ▸ hf.mono ξ hT.2
  -- after the time `a`, the solution is at levels above `0`
  obtain ⟨a, ha, hφa, hafter⟩ : ∃ a ∈ Ico t₀ T, φ a < ξ ∧ ∀ t ∈ Ioc a T, 0 < φ t := by
    rcases lt_or_ge 0 (φ t₀) with h₀ | h₀
    · by_cases hcon : ∃ t ∈ Icc t₀ T, φ t ≤ 0
      · obtain ⟨t, ht, hφt⟩ := hcon
        obtain ⟨r, hr, hr₀, hr₁⟩ := exists_last_crossing (g := fun s ↦ -φ s)
          (hcont.mono (Icc_subset_Icc ht.1 hT.2)).neg (by simpa using hφt)
          (by simpa [hφT] using hξ) ht.2
        exact ⟨r, ⟨ht.1.trans hr.1, hr.2⟩, by linarith, fun s hs ↦ by linarith [hr₁ s hs]⟩
      · push Not at hcon
        exact ⟨t₀, ⟨le_rfl, hT.1⟩, hφ₀, fun t ht ↦ hcon t ⟨ht.1.le, ht.2⟩⟩
    · obtain ⟨r, hr, hr₀, hr₁⟩ := exists_last_crossing (g := fun s ↦ -φ s)
        (hcont.mono (Icc_subset_Icc le_rfl hT.2)).neg (by simpa using h₀)
        (by simpa [hφT] using hξ) hT.1.le
      exact ⟨r, hr, by linarith, fun s hs ↦ by linarith [hr₁ s hs]⟩
  -- at some time `c` it rises
  have hsub : Icc a T ⊆ Icc t₀ τ := Icc_subset_Icc ha.1 hT.2
  obtain ⟨c, hc, hcpos⟩ : ∃ c ∈ Ioo a T, 0 < f c (φ c) := by
    by_contra! hcon
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a T) (hcont.mono hsub)
      (fun t ht ↦ (hφ t (hsub (interior_subset ht))).mono (interior_subset.trans hsub))
      fun t ht ↦ hcon t (by rwa [interior_Icc] at ht)
    linarith [this (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2.le]
  have hcI : c ∈ Icc t₀ τ := hsub (Ioo_subset_Icc_self hc)
  have hev : ∀ᶠ t in 𝓝[>] c, 0 < f t (φ t) := by
    have h₁ : ContinuousWithinAt (fun t ↦ f t (φ t)) (Icc t₀ τ) c :=
      (hf.continuous.comp_continuousOn (continuousOn_id.prodMk hcont)) c hcI
    exact (h₁.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (ha.1.trans_lt hc.1) (hc.2.trans_le hT.2)))).eventually (lt_mem_nhds hcpos)
  obtain ⟨b, hb, hbsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨d, hcd, hd⟩ := exists_between (lt_min hc.2 (mem_Ioi.mp hb))
  have hdT : d < T := hd.trans_le (min_le_left _ _)
  have hsub' : Icc c d ⊆ Icc t₀ τ := Icc_subset_Icc hcI.1 (hdT.le.trans hT.2)
  have hsm : StrictMonoOn φ (Icc c d) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (hcont.mono hsub') (fun t ht ↦ (hφ t (hsub' (interior_subset ht))).mono
      (interior_subset.trans hsub')) fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hbsub ⟨ht.1, ht.2.trans (hd.trans_le (min_le_right _ _))⟩
  -- a rational level `x₀` that it passes at the time `u`, and a rational value `r₀` below `f u x₀`
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_rat_btwn
    (hsm (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd)
  obtain ⟨u, hu, hφu⟩ := intermediate_value_Ioo hcd.le (hcont.mono hsub') ⟨hx₀, hx₀'⟩
  have hfu : 0 < f u x₀ := by
    rw [← hφu]
    exact hbsub ⟨hu.1, hu.2.trans (hd.trans_le (min_le_right _ _))⟩
  have hfcu : f c x₀ < f u x₀ := by
    rw [hfdef]
    linarith [mul_lt_mul_of_pos_left hu.1 hκθ]
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_rat_btwn (max_lt hfu hfcu)
  obtain ⟨s₀, hs₀, hfs₀⟩ := intermediate_value_Ioo hu.1.le (f := fun t ↦ f t x₀)
    (hf.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ (t, (x₀ : ℝ)))).continuousOn
    ⟨(le_max_right _ _).trans_lt hr₀, hr₀'⟩
  have hx₀ξ : (x₀ : ℝ) < ξ := by
    refine lt_of_le_of_ne (hφu ▸ hle u ⟨hcI.1.trans hu.1.le, hu.2.le.trans hdT.le⟩) fun heq ↦ ?_
    rw [heq] at hfu
    linarith [hf.mono ξ (hu.2.le.trans hdT.le)]
  have hs₀T : s₀ < T := hs₀.2.trans (hu.2.trans hdT)
  refine ⟨x₀, r₀, ?_, hx₀ξ, ?_, fun X hX δ hδ q hq ↦ ?_⟩
  · have := (hafter c ⟨hc.1, hc.2.le⟩).trans hx₀
    exact_mod_cast this.le
  · exact_mod_cast (le_max_left _ _).trans_lt hr₀
  have hq₀ : 0 < q := by linarith
  have hX₀ : 0 < X := by linarith
  have hstart : v + κ * (θ * s₀ - x₀) + σ * w x₀ = r₀ := by rw [← hfs₀, hfdef]
  filter_upwards [eventually_isLine hw hκ hθ hσ hq₀ hq hX₀ hδ hstart,
    eventually_gt_atTop 0] with m hm hm₀
  by_contra! hcon
  obtain ⟨p, hp⟩ : ∃ p, p = gridCorner q (X / m) s₀ x₀
    (gridValue (κ * θ / q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m))) := ⟨_, rfl⟩
  have hline : ∀ j < m, IsLine f q q (p j) (p (j + 1)) := fun j hj ↦ by
    rw [hp, hfdef]
    exact hm _ rfl j hj (hcon j hj.le).le
  have hp₀ : p 0 = (s₀, (x₀ : ℝ)) := by simp [hp, gridCorner]
  -- the upper polygon climbs to the level `ξ`, before the solution, and `f > 0` on it there
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
  obtain ⟨i, hi, s, hs, hsξ⟩ := exists_lineAt_eq (n := m') (fun i hi ↦ hline i (by lia))
    (y := ξ) (by
      rw [hp₀, hp, gridCorner]
      refine ⟨hx₀ξ.le, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ (by positivity)]
      linarith)
  have hφs₀ : φ s₀ ≤ x₀ := by
    rw [← hφu]
    exact (hsm ⟨hs₀.1.le, hs₀.2.le.trans hu.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hs₀.2).le
  have hsubT : Icc s₀ T ⊆ Icc t₀ τ := Icc_subset_Icc (hcI.1.trans hs₀.1.le) hT.2
  have hfirst := (upperPolygon_first (t := T) (φ := φ) hf hq hline (by rw [hp₀]; exact hφs₀)
    (by rw [hp₀]; exact hs₀T.le)
    (by rw [hp₀]; exact fun r hr ↦ (hφ r (hsubT hr)).mono hsubT) (by lia : i < m' + 1) hs
    (hφT.trans hsξ.symm)).2
  have hmem := ((hline i (by lia)).mem s hs).1
  rw [hsξ] at hmem
  rw [hφT] at hfirst
  linarith [div_pos (hline i (by lia)).pos hq₀]

end TimeMonotoneODEs
