/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.BrownianArrivals

/-!
# A Brownian path near a given level

From every given level, a Brownian path almost surely falls at once, faster than any given line, and
so it does backwards. This follows from Blumenthal's zero-one law, which Mathlib does not have yet;
here it follows from the bound for a chain that `Further/BrownianArrivals.lean` uses.

## Main statements

* `ae_exists_brownian_lt`, `ae_exists_brownian_lt_before`: the two facts above.
* `ae_uniqueFrom_of_brownian_below`: in the motivating example with zero initial variance, let `w`
  be a Brownian path at the levels below `0`. Then almost surely, (P) holds at the start, and the
  solution is unique.
* `ae_not_arrivesFromBelow_of_brownian_level`: at a given level, almost surely no solution arrives
  on a Brownian zero path.

## References

* `maths/4-motivating-example.md`, a start with zero variance
* `maths/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If a path stays above the line of slope `-c` from its start, then the chain that it drives, with
`κ + c` small, stays above half of its start. -/
theorem half_le_gridValue {g : ℝ → ℝ} {Z : ℕ → ℝ} {A κ c h r₀ : ℝ} {m : ℕ} (hA : 0 ≤ A)
    (hh : 0 ≤ h) (hr₀ : 0 < r₀) (hκ : 0 ≤ κ + c) (hκm : (κ + c) * (m * h) ≤ r₀ / 2)
    (hZ : ∀ n < m, Z n = g ((n + 1 : ℕ) * h) - g (n * h))
    (hg : ∀ n ≤ m, g 0 - c * (n * h) ≤ g (n * h)) :
    ∀ n ≤ m, r₀ / 2 ≤ gridValue A κ h r₀ Z n := by
  have hhalf (n : ℕ) (hn : n ≤ m) (h₁ : r₀ - κ * (n * h) + g (n * h) - g 0 ≤
      gridValue A κ h r₀ Z n) : r₀ / 2 ≤ gridValue A κ h r₀ Z n := by
    have h₂ : (κ + c) * (n * h) ≤ (κ + c) * (m * h) := by gcongr
    linarith [hg n hn]
  have key : ∀ n ≤ m, r₀ - κ * (n * h) + g (n * h) - g 0 ≤ gridValue A κ h r₀ Z n := by
    intro n
    induction n with
    | zero => simp [gridValue]
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      have h₂ : 0 ≤ h * (A / gridValue A κ h r₀ Z n) :=
        mul_nonneg hh (div_nonneg hA ((half_pos hr₀).le.trans (hhalf n (by omega) h₁)))
      rw [gridValue, hZ n (by omega)]
      push_cast at *
      linarith
  exact fun n hn ↦ hhalf n hn (key n hn)

/-- A random path whose increments over each grid of `[0, X]` are independent and Gaussian almost
surely does not stay above the line of slope `-c` from its start. -/
theorem measure_forall_line_le_eq_zero [IsProbabilityMeasure P] {g : Ω → ℝ → ℝ} {c X : ℝ}
    (hc : 0 ≤ c) (hX : 0 < X)
    (hZ : ∀ m : ℕ, 0 < m → ∃ Z : ℕ → Ω → ℝ, iIndepFun Z P ∧
      (∀ n, HasLaw (Z n) (gaussianReal 0 ((1 * √(X / m)).toNNReal ^ 2)) P) ∧
        ∀ n < m, ∀ ω, Z n ω = g ω ((n + 1 : ℕ) * (X / m)) - g ω (n * (X / m))) :
    P {ω | ∀ s ∈ Icc 0 X, g ω 0 - c * s ≤ g ω s} = 0 := by
  obtain ⟨p, hp, K, -, hbound⟩ := measure_lt_gridValue_le (P := P) (A := 1 / 4) (σ := 1)
    (by norm_num) one_pos hX (by norm_num) hc
  have hlim : Tendsto (fun r₀ : ℝ ↦ ENNReal.ofReal (K * r₀ ^ p)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).const_mul K
    rw [Real.zero_rpow hp.ne', mul_zero] at h₁
    simpa using (ENNReal.tendsto_ofReal h₁).mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  refine eventually_mem_nhdsWithin.mono fun r₀ (hr₀ : 0 < r₀) ↦ ?_
  have hκ : 0 ≤ r₀ / (2 * X) := by positivity
  obtain ⟨m, hm, hm₀⟩ := ((hbound (-c + r₀ / (2 * X)) (by linarith) r₀ hr₀ (r₀ / 4)
    (by positivity)).and (eventually_gt_atTop 0)).exists
  have hm₀' : (0 : ℝ) < m := by exact_mod_cast hm₀
  obtain ⟨Z, hZi, hZl, hZg⟩ := hZ m hm₀
  refine (measure_mono ?_).trans (hm Z hZi hZl)
  intro ω hω n hn
  refine (by linarith : r₀ / 4 < r₀ / 2).trans_le (half_le_gridValue (g := g ω) (c := c)
    (by norm_num) (by positivity) hr₀ (by linarith) (le_of_eq ?_) (fun n hn ↦ hZg n hn ω)
    (fun n hn ↦ hω _ ⟨by positivity, ?_⟩) n hn)
  · field_simp
    ring
  · calc (n : ℝ) * (X / m) ≤ m * (X / m) := by gcongr
      _ = X := by field_simp

variable {B : ℝ≥0 → Ω → ℝ}

/-- From a given level `x₀`, a Brownian path almost surely falls below every line at once. -/
theorem ae_exists_brownian_lt (hB : IsBrownianReal B P) {x₀ c X : ℝ} (hx₀ : 0 ≤ x₀) (hc : 0 ≤ c)
    (hX : 0 < X) :
    ∀ᵐ ω ∂P, ∃ s ∈ Icc 0 X, B (x₀ + s).toNNReal ω < B x₀.toNNReal ω - c * s := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h := measure_forall_line_le_eq_zero (P := P) (g := fun ω s ↦ B (x₀ + s).toNNReal ω) hc hX
    fun m hm ↦ ⟨fun n ω ↦ gridIncrement (fun x ↦ B x.toNNReal ω) 1 x₀ (X / m) n,
      (gridIncrement_brownian hB one_pos hx₀ (by positivity)).1,
      (gridIncrement_brownian hB one_pos hx₀ (by positivity)).2,
      fun n _ ω ↦ by simp [gridIncrement]⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
  by_contra! hcon
  exact hω fun s hs ↦ by simpa using hcon s hs

/-- So it does backwards from a given level `ξ > 0`: the increments over a grid of `[ξ - X, ξ]`, in
the reverse order and with the reverse sign, have the same law. -/
theorem ae_exists_brownian_lt_before (hB : IsBrownianReal B P) {ξ c X : ℝ} (hc : 0 ≤ c)
    (hX : 0 < X) (hXξ : X ≤ ξ) :
    ∀ᵐ ω ∂P, ∃ s ∈ Icc 0 X, B (ξ - s).toNNReal ω < B ξ.toNNReal ω - c * s := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h := measure_forall_line_le_eq_zero (P := P) (g := fun ω s ↦ B (ξ - s).toNNReal ω) hc hX
    fun m hm ↦ by
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      obtain ⟨h₁, h₂⟩ := gridIncrement_brownian hB.neg one_pos (sub_nonneg.mpr hXξ)
        (h := X / m) (by positivity)
      obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ, ∀ n, e n = if n < m then m - 1 - n else n := ⟨_, fun _ ↦ rfl⟩
      have hinj : Function.Injective e := fun a b hab ↦ by
        rw [he, he] at hab
        split_ifs at hab <;> omega
      refine ⟨_, h₁.precomp hinj, fun n ↦ h₂ (e n), fun n hn ω ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - 1 - n, by omega⟩
      have hk : e n = k := by rw [he, ite_eq_left hn]; omega
      have h₃ : ξ - X + (k + 1 : ℕ) * (X / (n + k + 1 : ℕ)) = ξ - n * (X / (n + k + 1 : ℕ)) := by
        push_cast at hm' ⊢
        field_simp
        ring
      have h₄ : ξ - X + k * (X / (n + k + 1 : ℕ)) = ξ - (n + 1 : ℕ) * (X / (n + k + 1 : ℕ)) := by
        push_cast at hm' ⊢
        field_simp
        ring
      simp only [gridIncrement, hk, h₃, h₄, Pi.neg_apply]
      ring
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
  by_contra! hcon
  exact hω fun s hs ↦ by simpa using hcon s hs

/-- A Brownian path is almost surely positive at times arbitrarily close to its start. -/
theorem ae_frequently_brownian_pos (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < B s.toNNReal ω := by
  have h : ∀ᵐ ω ∂P, ∀ X : ℚ, 0 < X →
      ∃ s ∈ Icc (0 : ℝ) X, (-B) (0 + s).toNNReal ω < (-B) (0 : ℝ).toNNReal ω - 0 * s := by
    simp only [ae_all_iff]
    exact fun X hX ↦ ae_exists_brownian_lt hB.neg le_rfl le_rfl (by exact_mod_cast hX)
  filter_upwards [h, hB.eval_zero_ae_eq_zero] with ω hω h₀
  refine frequently_iff.mpr fun {U} hU ↦ ?_
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨X, hX₀, hX⟩ := exists_rat_btwn (mem_Ioi.mp hu)
  obtain ⟨s, hs, hlt⟩ := hω X (by exact_mod_cast hX₀)
  have hpos : 0 < B s.toNNReal ω := by simpa [h₀] using hlt
  have hs₀ : s ≠ 0 := fun h ↦ by simp [h, h₀] at hpos
  exact ⟨s, hsub ⟨hs.1.lt_of_ne hs₀.symm, hs.2.trans_lt hX⟩, hpos⟩

/-- **A start with zero variance, with a Brownian path below it.** Almost surely, for every
continuous path `w` that is Brownian at the levels below `0`, whatever it is above, the start has
(P) and the solution is unique. -/
theorem ae_uniqueFrom_of_brownian_below (hB : IsBrownianReal B P) {κ θ σ : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) (hσ : 0 < σ) : ∀ᵐ ω ∂P, ∀ w : ℝ → ℝ, Continuous w →
      (∀ s ≥ 0, w (-s) = B s.toNNReal ω) →
        BlockedBelowAbove (fun t x ↦ κ * (θ * t - x) + σ * w x) 0 0 ∧
          UniqueFrom (fun t x ↦ κ * (θ * t - x) + σ * w x) 0 0 := by
  filter_upwards [ae_frequently_brownian_pos hB, hB.eval_zero_ae_eq_zero] with ω hω h₀ w hw hwB
  have hκθ := mul_pos hκ hθ
  have hw₀ : w 0 = 0 := by simpa [h₀] using hwB 0 le_rfl
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hfs : StrictInTime f := fun x s t hst ↦ by
    have := mul_lt_mul_of_pos_left hst hκθ
    simp only [hf]
    linarith
  have hfm : TimeMonotone f := ⟨hf ▸ by unfold Function.uncurry; fun_prop,
    fun s t hst x ↦ (hfs x).monotone hst⟩
  have hP : BlockedBelowAbove f 0 0 := by
    refine ⟨⟨0, le_rfl, ?_⟩, fun h ↦ ?_⟩
    · refine (hω.and_eventually eventually_mem_nhdsWithin).mono fun s ⟨hs, hs₀⟩ ↦ ?_
      have hs₀ : 0 < s := hs₀
      have h₁ : f (0 + 0 * s) (0 - s) = κ * s + σ * B s.toNNReal ω := by
        rw [hf, ← hwB s hs₀.le]
        ring_nf
      rw [h₁]
      positivity
    · obtain ⟨t, h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.mp h
      have h₃ := (le_zeroPath_iff hfm).mp h₂.le
      have h₄ : f t 0 = κ * θ * t := by rw [hf]; simp only [hw₀]; ring
      rw [h₄] at h₃
      exact absurd (mul_pos hκθ (EReal.coe_lt_coe_iff.mp h₁)) h₃.not_gt
  rw [← hf]
  exact ⟨hP, fun T₁ T₂ φ₁ φ₂ h₁ h₂ ↦
    (uniqueness_of_blocked hfm hP (fun x _ _ ↦ hfs.eq_essLimsup hfm x) h₁ h₂).1⟩

/-- At a given level `ξ > 0`, almost surely no solution arrives on a Brownian zero path, for any
parameters. -/
theorem ae_not_arrivesFromBelow_of_brownian_level (hB : IsBrownianReal B P) {v κ θ σ ξ : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, ∀ τ, v + κ * (θ * τ - ξ) + σ * B ξ.toNNReal ω = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) τ ξ := by
  have h : ∀ᵐ ω ∂P, ∀ X : ℚ, 0 < X → (X : ℝ) ≤ ξ →
      ∃ s ∈ Icc (0 : ℝ) X, B (ξ - s).toNNReal ω < B ξ.toNNReal ω - κ / σ * s := by
    simp only [ae_all_iff]
    exact fun X hX hXξ ↦ ae_exists_brownian_lt_before hB (by positivity) (by exact_mod_cast hX) hXξ
  filter_upwards [hB.cont, h] with ω hω hall τ hτ harr
  have hf := timeMonotone_pathField (v := v) (σ := σ) (κ := κ) (θ := θ)
    (hω.comp continuous_real_toNNReal) (mul_pos hκ hθ)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (harr.eventually_nonneg hf)
  obtain ⟨X, hX₀, hX⟩ := exists_rat_btwn (lt_min (sub_pos.mpr (mem_Iio.mp hl)) hξ)
  obtain ⟨s, hs, hlt⟩ := hall X (by exact_mod_cast hX₀) (hX.le.trans (min_le_right _ _))
  have hs₀ : 0 < s := hs.1.lt_of_ne fun h ↦ by simp [← h] at hlt
  have hXl := hX.trans_le (min_le_left _ _)
  have h₁ : 0 ≤ v + κ * (θ * τ - (ξ - s)) + σ * B (ξ - s).toNNReal ω :=
    hsub ⟨by linarith [hs.2], by linarith⟩
  have h₂ := mul_lt_mul_of_pos_left hlt hσ
  have h₃ : σ * (B ξ.toNNReal ω - κ / σ * s) = σ * B ξ.toNNReal ω - κ * s := by field_simp
  linarith

end TimeMonotoneODEs
