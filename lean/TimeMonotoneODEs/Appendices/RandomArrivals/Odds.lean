/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.RandomArrivals.BrownianArrivals
public import TimeMonotoneODEs.Appendices.RandomArrivals.ComesToBefore
public import TimeMonotoneODEs.Appendices.RandomArrivals.ScaleDensity

/-!
# The odds along a solution, on a Brownian path

In the motivating example, `f t x = v + κ (θ t - x) + σ w x`, let `w` be a Brownian path, and follow
`f` along the solution from a point where `f = r₀`. The probability that `f` comes to `b` before `c`
is a ratio of integrals of `scaleDensity`. Close to the zero path only `2 κ θ / σ²` matters, as `f`
doubles before it halves with odds `2 ^ (2 κ θ / σ² - 1)`. The other results do not use this.

## Main statements

* `measure_comesToBefore`: the two probabilities, for `0 < c < r₀ < b`.
* `tendsto_odds`: the odds that `f` doubles from `r` before it halves, as `r → 0`.

## References

* `maths/appendices/f-random-arrivals.md`, the remark on the odds
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {a κ σ X r₀ b c q M : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The chain of the lower polygon comes to `b / q` or above, before it falls to `c`, with a
probability close to `∫_c^r₀ / ∫_c^b` of `scaleDensity`, or less. -/
theorem eventually_measure_lowerPolygon_le (ha : 0 < a) (hσ : 0 < σ) (hX : 0 < X) (hc : 0 < c)
    (hr₀ : c < r₀) (hM : ∀ u ∈ Icc c b, scaleDensity a κ σ u ≤ M) (hq : 1 < q) (hqb : r₀ < b / q)
    {F : ℝ → ℝ} (hF : F = fun y ↦ ∫ s in r₀..y, scaleDensity a κ σ s) :
    ∀ᶠ m : ℕ in atTop, ∀ Z : ℕ → Ω → ℝ, iIndepFun Z P →
      (∀ n, HasLaw (Z n) (gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2)) P) →
      P {ω | ∃ n ≤ m, b / q ≤ gridValue (a * q) κ (X / m) r₀ (Z · ω) n ∧
        ∀ i ≤ n, c < gridValue (a * q) κ (X / m) r₀ (Z · ω) i} ≤
          ENNReal.ofReal ((F r₀ - F (c / q) + X * (a * (q - 1) * M / c + (q - 1))) /
            (F (b / q) - F (c / q))) := by
  have hq₀ : 0 < q := by linarith
  have hr : 0 < r₀ := hc.trans hr₀
  have hb : 0 < b := by
    have := hr.trans hqb
    rwa [lt_div_iff₀ hq₀, zero_mul] at this
  have hcq : c / q < c := div_lt_self hc hq
  have hbq : b / q < b := div_lt_self hb hq
  have hcq₀ : 0 < c / q := div_pos hc hq₀
  have hpos : ∀ x ∈ Icc (c / q) b, 0 < x := fun x hx ↦ hcq₀.trans_le hx.1
  have hmono : StrictMonoOn F (Ioi 0) := hF ▸ strictMonoOn_integral_scaleDensity hr
  have hM₀ : 0 ≤ M := (scaleDensity_pos hr).le.trans (hM r₀ ⟨hr₀.le, (hqb.trans hbq).le⟩)
  refine (eventually_measure_exists_gridValue_mem_le (P := P) (A := a * q) (κ := κ) (r₀ := r₀)
    (G := fun x ↦ F x - F (c / q)) (S := Ici (b / q)) (ε := q - 1) (l := a * (q - 1) * M / c)
    (L := F (b / q) - F (c / q)) hσ hX hcq₀ hcq hbq
    (fun x hx ↦ (hF ▸ hasDerivAt_integral_scaleDensity hr (hpos x hx)).sub_const _)
    (fun x hx ↦ hasDerivAt_scaleDensity (hpos x hx))
    (fun x hx ↦ hasDerivAt_deriv_scaleDensity (hpos x hx))
    (continuousOn_deriv_deriv_scaleDensity.mono hpos)
    (fun x hx ↦ sub_nonneg.mpr (hmono.monotoneOn hcq₀ (hpos x hx) hx.1)) ⟨hr₀, hqb⟩
    (sub_pos.mpr (hmono hcq₀ (hr.trans hqb) ((hcq.trans hr₀).trans hqb)))
    (div_nonneg (mul_nonneg (mul_nonneg ha.le (by linarith)) hM₀) hc.le) (by linarith)
    (fun r hr' ↦ ?_) fun x (hx : b / q ≤ x) ↦ ⟨fun h ↦ (h.2.trans_le hx).false, ?_⟩).mono
      fun m hm Z hZ hlaw ↦ (measure_mono ?_).trans (hm Z hZ hlaw)
  · have h₀ : 0 < r := hc.trans hr'.1
    have h₁ : scaleDensity a κ σ r * (a * q / r - κ) + (2 * κ / σ ^ 2 - 2 * a / σ ^ 2 / r) *
        scaleDensity a κ σ r / 2 * σ ^ 2 = a * (q - 1) * scaleDensity a κ σ r / r := by
      field_simp
      ring
    rw [h₁]
    exact div_le_div₀ (mul_nonneg (mul_nonneg ha.le (by linarith)) hM₀)
      (mul_le_mul_of_nonneg_left (hM r ⟨hr'.1.le, (hr'.2.trans hbq).le⟩)
        (mul_nonneg ha.le (by linarith))) hc hr'.1.le
  · have h₁ : b / q ≤ max (c / q) (min x b) := (le_min hx hbq.le).trans (le_max_right _ _)
    exact sub_le_sub_right (hmono.monotoneOn (hr.trans hqb) ((hr.trans hqb).trans_le h₁) h₁) _
  · rintro ω ⟨n, hn, hbn, hcn⟩
    classical
    have hex : ∃ n, b / q ≤ gridValue (a * q) κ (X / m) r₀ (Z · ω) n := ⟨n, hbn⟩
    have hle := Nat.find_min' hex hbn
    exact ⟨Nat.find hex, hle.trans hn, Nat.find_spec hex, fun i hi ↦
      ⟨hcn i (hi.le.trans hle), not_le.mp (Nat.find_min hex hi)⟩⟩

/-- The chain of the upper polygon comes to `q c` or below, before it rises to `b`, with a
probability close to `∫_r₀^b / ∫_c^b` of `scaleDensity`, or less. -/
theorem eventually_measure_upperPolygon_le (ha : 0 < a) (hσ : 0 < σ) (hX : 0 < X) (hc : 0 < c)
    (hr₀ : r₀ < b) (hM : ∀ u ∈ Icc c b, scaleDensity a κ σ u ≤ M) (hq : 1 < q) (hqc : q * c < r₀)
    {F : ℝ → ℝ} (hF : F = fun y ↦ ∫ s in r₀..y, scaleDensity a κ σ s) :
    ∀ᶠ m : ℕ in atTop, ∀ Z : ℕ → Ω → ℝ, iIndepFun Z P →
      (∀ n, HasLaw (Z n) (gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2)) P) →
      P {ω | ∃ n ≤ m, gridValue (a / q) κ (X / m) r₀ (Z · ω) n ≤ q * c ∧
        ∀ i ≤ n, gridValue (a / q) κ (X / m) r₀ (Z · ω) i < b} ≤
          ENNReal.ofReal ((F (q * b) - F r₀ + X * (a * (q - 1) * M / c + (q - 1))) /
            (F (q * b) - F (q * c))) := by
  have hq₀ : 0 < q := by linarith
  have hcq : c < q * c := lt_mul_of_one_lt_left hc hq
  have hr : 0 < r₀ := (hc.trans hcq).trans hqc
  have hb : 0 < b := hr.trans hr₀
  have hbq : b < q * b := lt_mul_of_one_lt_left hb hq
  have hpos : ∀ x ∈ Icc c (q * b), 0 < x := fun x hx ↦ hc.trans_le hx.1
  have hmono : StrictMonoOn F (Ioi 0) := hF ▸ strictMonoOn_integral_scaleDensity hr
  have hM₀ : 0 ≤ M := (scaleDensity_pos hr).le.trans (hM r₀ ⟨(hcq.trans hqc).le, hr₀.le⟩)
  refine (eventually_measure_exists_gridValue_mem_le (P := P) (A := a / q) (κ := κ) (r₀ := r₀)
    (G := fun x ↦ F (q * b) - F x) (S := Iic (q * c)) (ε := q - 1) (l := a * (q - 1) * M / c)
    (L := F (q * b) - F (q * c)) hσ hX hc hcq hbq
    (fun x hx ↦ (hF ▸ hasDerivAt_integral_scaleDensity hr (hpos x hx)).const_sub _)
    (fun x hx ↦ (hasDerivAt_scaleDensity (hpos x hx)).fun_neg)
    (fun x hx ↦ (hasDerivAt_deriv_scaleDensity (hpos x hx)).fun_neg)
    (continuousOn_deriv_deriv_scaleDensity.mono hpos).fun_neg
    (fun x hx ↦ sub_nonneg.mpr (hmono.monotoneOn (hpos x hx) (hb.trans hbq) hx.2)) ⟨hqc, hr₀⟩
    (sub_pos.mpr (hmono (hc.trans hcq) (hb.trans hbq) ((hqc.trans hr₀).trans hbq)))
    (div_nonneg (mul_nonneg (mul_nonneg ha.le (by linarith)) hM₀) hc.le) (by linarith)
    (fun r hr' ↦ ?_) fun x (hx : x ≤ q * c) ↦ ⟨fun h ↦ (h.1.trans_le hx).false, ?_⟩).mono
      fun m hm Z hZ hlaw ↦ (measure_mono ?_).trans (hm Z hZ hlaw)
  · have h₀ : 0 < r := (hc.trans hcq).trans hr'.1
    have h₁ : -scaleDensity a κ σ r * (a / q / r - κ) + -((2 * κ / σ ^ 2 - 2 * a / σ ^ 2 / r) *
        scaleDensity a κ σ r) / 2 * σ ^ 2 = a * (1 - q⁻¹) * scaleDensity a κ σ r / r := by
      field_simp
      ring
    have h₂ : 1 - q⁻¹ ≤ q - 1 := by
      have : q * q⁻¹ = 1 := mul_inv_cancel₀ hq₀.ne'
      nlinarith [sq_nonneg (q - 1), inv_pos.mpr hq₀]
    rw [h₁]
    refine div_le_div₀ (mul_nonneg (mul_nonneg ha.le (by linarith)) hM₀)
      (mul_le_mul (mul_le_mul_of_nonneg_left h₂ ha.le)
        (hM r ⟨(hcq.trans hr'.1).le, hr'.2.le⟩) (scaleDensity_pos h₀).le
        (mul_nonneg ha.le (by linarith))) hc (hcq.trans hr'.1).le
  · have h₁ : max c (min x (q * b)) ≤ q * c := max_le hcq.le ((min_le_left _ _).trans hx)
    exact sub_le_sub_left (hmono.monotoneOn (hc.trans_le (le_max_left _ _)) (hc.trans hcq) h₁) _
  · rintro ω ⟨n, hn, hbn, hcn⟩
    classical
    have hex : ∃ n, gridValue (a / q) κ (X / m) r₀ (Z · ω) n ≤ q * c := ⟨n, hbn⟩
    have hle := Nat.find_min' hex hbn
    exact ⟨Nat.find hex, hle.trans hn, Nat.find_spec hex, fun i hi ↦
      ⟨not_le.mp (Nat.find_min hex hi), hcn i (hi.le.trans hle)⟩⟩

omit [IsProbabilityMeasure P] in
/-- Independent Gaussian variables with the same law do not all stay below a bound. -/
theorem measure_forall_le_eq_zero {Z : ℕ → Ω → ℝ} {s : ℝ≥0} (hs : s ≠ 0) (hZ : iIndepFun Z P)
    (hlaw : ∀ n, HasLaw (Z n) (gaussianReal 0 s) P) (C : ℝ) : P {ω | ∀ n, Z n ω ≤ C} = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = gaussianReal 0 s (Iic C) := ⟨_, rfl⟩
  have hp₁ : p < 1 := by
    rw [hp]
    refine lt_of_le_of_ne prob_le_one fun h ↦ ?_
    have h₀ := (prob_compl_eq_zero_iff measurableSet_Iic).mpr h
    rw [compl_Iic] at h₀
    simpa using gaussianReal_absolutelyContinuous' 0 hs h₀
  have hN : ∀ N : ℕ, P {ω | ∀ n, Z n ω ≤ C} ≤ p ^ N := fun N ↦ by
    calc P {ω | ∀ n, Z n ω ≤ C} ≤ P (⋂ n ∈ Finset.range N, Z n ⁻¹' Iic C) :=
          measure_mono fun ω hω ↦ by simpa using fun n _ ↦ hω n
      _ = ∏ n ∈ Finset.range N, P (Z n ⁻¹' Iic C) :=
          hZ.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_Iic
      _ = p ^ N := by
          rw [Finset.prod_congr rfl fun n _ ↦ (Measure.map_apply_of_aemeasurable
            (hlaw n).aemeasurable measurableSet_Iic).symm.trans (by rw [(hlaw n).map_eq, ← hp]),
            Finset.prod_const, Finset.card_range]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp₁) hN) zero_le
variable {B : ℝ≥0 → Ω → ℝ} {v θ x₀ : ℝ}

omit [IsProbabilityMeasure P] in
/-- A bound on the union of a growing family of events, from bounds that depend on a ratio
`q > 1` and tend to `p` as `q → 1`. -/
theorem measure_iUnion_le_of_tendsto {E : ℕ → Set Ω} (hE : Monotone E) {β : ℕ → ℝ → ℝ} {p : ℝ}
    (hβ : ∀ N, Tendsto (β N) (𝓝[>] 1) (𝓝 p))
    (h : ∀ N, ∀ᶠ q in 𝓝[>] 1, P (E N) ≤ ENNReal.ofReal (β N q)) :
    P (⋃ N, E N) ≤ ENNReal.ofReal p := by
  rw [hE.measure_iUnion]
  exact iSup_le fun N ↦ ge_of_tendsto (ENNReal.tendsto_ofReal (hβ N)) (h N)

/-- **The odds.** Let `w` be a Brownian path, and follow `f` along the solution from the level `x₀`
and the time at which `f = r₀`, with `0 < c < r₀ < b`. Then `f` comes to `b` before `c` with
probability `∫_c^r₀ / ∫_c^b`, and to `c` before `b` with probability `∫_r₀^b / ∫_c^b`, where the
integrals are of `u ^ (-2 κ θ / σ²) exp (2 κ u / σ²)`. -/
theorem measure_comesToBefore (hB : IsBrownianReal B P) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hx₀ : 0 ≤ x₀) (hc : 0 < c) (hcr : c < r₀) (hrb : r₀ < b) {τ : Ω → ℝ}
    (hτ : ∀ ω, v + κ * (θ * τ ω - x₀) + σ * B x₀.toNNReal ω = r₀) :
    P {ω | ComesToBefore (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) (τ ω) x₀ b c} =
        ENNReal.ofReal ((∫ u in c..r₀, scaleDensity (κ * θ) κ σ u) /
          ∫ u in c..b, scaleDensity (κ * θ) κ σ u) ∧
      P {ω | ComesToBefore (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) (τ ω) x₀ c b} =
        ENNReal.ofReal ((∫ u in r₀..b, scaleDensity (κ * θ) κ σ u) /
          ∫ u in c..b, scaleDensity (κ * θ) κ σ u) := by
  have hκθ := mul_pos hκ hθ
  have hr₀ : 0 < r₀ := hc.trans hcr
  have hb : 0 < b := hr₀.trans hrb
  obtain ⟨f, hf⟩ : ∃ f : Ω → ℝ → ℝ → ℝ,
    f = fun ω t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y ↦ ∫ s in r₀..y, scaleDensity (κ * θ) κ σ s := ⟨_, rfl⟩
  have hFr : F r₀ = 0 := by rw [hF]; exact intervalIntegral.integral_same
  have hFc : ∫ u in c..r₀, scaleDensity (κ * θ) κ σ u = F r₀ - F c := by
    rw [hFr, hF, zero_sub, ← intervalIntegral.integral_symm]
  have hFb : ∫ u in r₀..b, scaleDensity (κ * θ) κ σ u = F b - F r₀ := by rw [hFr, hF, sub_zero]
  have hFcb : ∫ u in c..b, scaleDensity (κ * θ) κ σ u = F b - F c := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_scaleDensity hc hr₀)
      (intervalIntegrable_scaleDensity hr₀ hb), hFc, hFb]
    ring
  have hmono : StrictMonoOn F (Ioi 0) := hF ▸ strictMonoOn_integral_scaleDensity hr₀
  have hcbF : 0 < F b - F c := sub_pos.mpr (hmono hc hb (hcr.trans hrb))
  have hFcont : ∀ x > 0, ContinuousAt F x := fun x hx ↦
    hF ▸ (hasDerivAt_integral_scaleDensity hr₀ hx).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := b)).exists_bound_of_continuousOn
    (f := scaleDensity (κ * θ) κ σ) (continuousOn_scaleDensity.mono fun x hx ↦ hc.trans_le hx.1)
  replace hM : ∀ u ∈ Icc c b, scaleDensity (κ * θ) κ σ u ≤ M := fun u hu ↦
    (le_abs_self _).trans (hM u hu)
  -- the error for the ratio `q` and the levels `X`
  have herr : ∀ X : ℝ, Tendsto (fun q : ℝ ↦ X * (κ * θ * (q - 1) * M / c + (q - 1))) (𝓝[>] 1)
      (𝓝 0) := fun X ↦ by
    have : Continuous fun q : ℝ ↦ X * (κ * θ * (q - 1) * M / c + (q - 1)) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hdiv : ∀ x > 0, Tendsto (fun q ↦ F (x / q)) (𝓝[>] 1) (𝓝 (F x)) := fun x hx ↦ by
    have h : Tendsto (fun q : ℝ ↦ x / q) (𝓝[>] 1) (𝓝 (x / 1)) :=
      (tendsto_const_nhds.div tendsto_id one_ne_zero).mono_left nhdsWithin_le_nhds
    rw [div_one] at h
    exact (hFcont x hx).tendsto.comp h
  have hmul : ∀ x > 0, Tendsto (fun q ↦ F (q * x)) (𝓝[>] 1) (𝓝 (F x)) := fun x hx ↦ by
    have h : Tendsto (fun q : ℝ ↦ q * x) (𝓝[>] 1) (𝓝 (1 * x)) :=
      (tendsto_id.mul_const x).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h
    exact (hFcont x hx).tendsto.comp h
  have hstart : ∀ ω, f ω (τ ω) x₀ = r₀ := fun ω ↦ by rw [hf]; exact hτ ω
  -- the event that `f` comes to `y` before `z`, up to the level `x₀ + N + 1`
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ → ℕ → Set Ω, E = fun y z N ↦ {ω | Continuous (B · ω) ∧
      ∃ T φ, IsSolution (f ω) (τ ω) x₀ T φ ∧ ∃ t ∈ Ico (τ ω) T, f ω t (φ t) = y ∧
        (∀ s ∈ Ico (τ ω) t, f ω s (φ s) ∈ uIoo z y) ∧ φ t ≤ x₀ + (N + 1 : ℕ)} := ⟨_, rfl⟩
  have hEmono : ∀ y z, Monotone (E y z) := fun y z i j hij ω hω ↦ by
    rw [hE] at hω ⊢
    obtain ⟨hω, T, φ, hφ, t, ht, hy, hz, hle⟩ := hω
    exact ⟨hω, T, φ, hφ, t, ht, hy, hz, hle.trans (by gcongr)⟩
  have hEU : ∀ y z, r₀ ∈ uIoo z y → P {ω | ComesToBefore (f ω) (τ ω) x₀ y z} ≤ P (⋃ N, E y z N) :=
    fun y z hyz ↦ by
      refine measure_mono_ae ?_
      filter_upwards [hB.cont] with ω hω hcom
      have hfc : Continuous (Function.uncurry (f ω)) := by
        rw [hf]
        exact (timeMonotone_pathField (hω.comp continuous_real_toNNReal) hκθ).continuous
      obtain ⟨T, φ, hφ, t, ht, hy, hz⟩ :=
        ComesToBefore.exists_mem hfc hcom (by rwa [hstart ω])
      obtain ⟨N, hN⟩ := exists_nat_ge (φ t - x₀)
      rw [mem_iUnion, hE]
      exact ⟨N, hω, T, φ, hφ, t, ht, hy, hz, by push_cast; linarith⟩
  have hup : P {ω | ComesToBefore (f ω) (τ ω) x₀ b c} ≤
      ENNReal.ofReal ((F r₀ - F c) / (F b - F c)) := by
    refine (hEU b c (by rw [uIoo_of_lt (hcr.trans hrb)]; exact ⟨hcr, hrb⟩)).trans
      (measure_iUnion_le_of_tendsto (hEmono b c)
        (β := fun N q ↦ (F r₀ - F (c / q) + (N + 1 : ℕ) * (κ * θ * (q - 1) * M / c + (q - 1))) /
          (F (b / q) - F (c / q))) (fun N ↦ ?_) fun N ↦ ?_)
    · have h := (((tendsto_const_nhds (x := F r₀)).sub (hdiv c hc)).add (herr (N + 1 : ℕ))).div
        ((hdiv b hb).sub (hdiv c hc)) hcbF.ne'
      rw [add_zero] at h
      exact h
    · have hX : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      filter_upwards [Ioo_mem_nhdsGT ((one_lt_div hr₀).mpr hrb)] with q hq
      have hqb : r₀ < b / q := by
        rw [lt_div_iff₀ (by linarith [hq.1])]
        have := (lt_div_iff₀ hr₀).mp hq.2
        linarith
      refine le_trans (measure_mono ?_) (measure_eventually_mem_le (s := fun m : ℕ ↦ {ω | ∃ n ≤ m,
        b / q ≤ gridValue (κ * θ * q) κ ((N + 1 : ℕ) / m) r₀
          (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ ((N + 1 : ℕ) / m)) n ∧ ∀ i ≤ n,
            c < gridValue (κ * θ * q) κ ((N + 1 : ℕ) / m) r₀
              (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ ((N + 1 : ℕ) / m)) i}) ?_)
      · intro ω hω
        rw [hE] at hω
        obtain ⟨hω, T, φ, hφ, t, ht, hy, hz, hle⟩ := hω
        rw [hf] at hφ hy hz
        rw [uIoo_of_lt (hcr.trans hrb)] at hz
        exact eventually_exists_le_gridValue (hω.comp continuous_real_toNNReal) hκ hθ hσ hq.1 hX hc
          (hτ ω) hφ ht hy (fun s hs ↦ hs.2.lt_or_eq.elim (fun h ↦ (hz s ⟨hs.1, h⟩).1)
            fun h ↦ by rw [h]; exact (hcr.trans hrb).trans_eq hy.symm) hle
      · filter_upwards [eventually_measure_lowerPolygon_le (P := P) hκθ hσ hX hc hcr hM hq.1 hqb hF]
          with m hm
        obtain ⟨h₁, h₂⟩ := gridIncrement_brownian hB hσ hx₀ (h := ((N + 1 : ℕ) : ℝ) / m)
          (by positivity)
        exact hm _ h₁ h₂
  have hdown : P {ω | ComesToBefore (f ω) (τ ω) x₀ c b} ≤
      ENNReal.ofReal ((F b - F r₀) / (F b - F c)) := by
    refine (hEU c b (by rw [uIoo_comm, uIoo_of_lt (hcr.trans hrb)]; exact ⟨hcr, hrb⟩)).trans
      (measure_iUnion_le_of_tendsto (hEmono c b)
        (β := fun N q ↦ (F (q * b) - F r₀ + (N + 1 : ℕ) * (κ * θ * (q - 1) * M / c + (q - 1))) /
          (F (q * b) - F (q * c))) (fun N ↦ ?_) fun N ↦ ?_)
    · have h := (((hmul b hb).sub (tendsto_const_nhds (x := F r₀))).add (herr (N + 1 : ℕ))).div
        ((hmul b hb).sub (hmul c hc)) hcbF.ne'
      rw [add_zero] at h
      exact h
    · have hX : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      filter_upwards [Ioo_mem_nhdsGT ((one_lt_div hc).mpr hcr)] with q hq
      have hqc : q * c < r₀ := (lt_div_iff₀ hc).mp hq.2
      refine le_trans (measure_mono ?_) (measure_eventually_mem_le (s := fun m : ℕ ↦ {ω | ∃ n ≤ m,
        gridValue (κ * θ / q) κ ((N + 1 : ℕ) / m) r₀
          (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ ((N + 1 : ℕ) / m)) n ≤ q * c ∧ ∀ i ≤ n,
            gridValue (κ * θ / q) κ ((N + 1 : ℕ) / m) r₀
              (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ ((N + 1 : ℕ) / m)) i < b}) ?_)
      · intro ω hω
        rw [hE] at hω
        obtain ⟨hω, T, φ, hφ, t, ht, hy, hz, hle⟩ := hω
        rw [hf] at hφ hy hz
        rw [uIoo_comm, uIoo_of_lt (hcr.trans hrb)] at hz
        exact eventually_exists_gridValue_le (hω.comp continuous_real_toNNReal) hκ hθ hσ hq.1 hX hc
          (hτ ω) hφ ht hy (fun s hs ↦ hs.2.lt_or_eq.elim
            (fun h ↦ ⟨(hz s ⟨hs.1, h⟩).1.le, (hz s ⟨hs.1, h⟩).2⟩)
            fun h ↦ by rw [h]; exact ⟨hy.ge, hy.trans_lt (hcr.trans hrb)⟩) hle
      · filter_upwards [eventually_measure_upperPolygon_le (P := P) hκθ hσ hX hc hrb hM hq.1 hqc hF]
          with m hm
        obtain ⟨h₁, h₂⟩ := gridIncrement_brownian hB hσ hx₀ (h := ((N + 1 : ℕ) : ℝ) / m)
          (by positivity)
        exact hm _ h₁ h₂
  -- one of the two happens
  have hone : 1 ≤ P {ω | ComesToBefore (f ω) (τ ω) x₀ b c} +
      P {ω | ComesToBefore (f ω) (τ ω) x₀ c b} := by
    refine le_trans ?_ (measure_union_le _ _)
    rw [← measure_univ (μ := P)]
    refine measure_mono_ae ?_
    obtain ⟨h₁, h₂⟩ := gridIncrement_brownian hB hσ hx₀ zero_le_one
    have h₃ := measure_forall_le_eq_zero (by simpa using hσ) h₁ h₂ (b - c + κ)
    filter_upwards [hB.cont, measure_eq_zero_iff_ae_notMem.mp h₃] with ω hω hω' _
    by_contra hcon
    refine hω' fun n ↦ ?_
    rcases comesToBefore_or_gridIncrement_le (v := v) (σ := σ) (x₀ := x₀) (t₀ := τ ω) (c := c)
      (b := b) (hω.comp continuous_real_toNNReal) hκ hθ hc
      (by simpa only [Function.comp, hτ ω] using ⟨hcr, hrb⟩) (n + 1) with h | h | h
    · exact absurd (Or.inl (by rw [hf]; exact h)) hcon
    · exact absurd (Or.inr (by rw [hf]; exact h)) hcon
    · exact h n n.lt_succ_self
  rw [hFc, hFb, hFcb]
  rw [hf] at hup hdown hone
  have hsum : ENNReal.ofReal ((F r₀ - F c) / (F b - F c)) +
      ENNReal.ofReal ((F b - F r₀) / (F b - F c)) = 1 := by
    have h₁ : 0 ≤ F r₀ - F c := sub_nonneg.mpr (hmono hc hr₀ hcr).le
    have h₂ : 0 ≤ F b - F r₀ := sub_nonneg.mpr (hmono hr₀ hb hrb).le
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
      show F r₀ - F c + (F b - F r₀) = F b - F c by ring, div_self hcbF.ne', ENNReal.ofReal_one]
  rw [← hsum] at hone
  constructor
  · refine le_antisymm hup ?_
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hone.trans (by gcongr))
  · refine le_antisymm hdown ?_
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (hone.trans (by gcongr))

/-- **The odds close to the zero path.** As `r → 0`, the odds that `f` doubles from `r` before it
halves tend to `2 ^ (2 κ θ / σ² - 1)`. The start `(τ r ω, x₀)` is the point of the level `x₀` at
which `f = r`. -/
theorem tendsto_odds (hB : IsBrownianReal B P) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hx₀ : 0 ≤ x₀) {τ : ℝ → Ω → ℝ}
    (hτ : ∀ r ω, v + κ * (θ * τ r ω - x₀) + σ * B x₀.toNNReal ω = r) :
    Tendsto (fun r ↦
      P.real {ω | ComesToBefore (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) (τ r ω) x₀
        (2 * r) (r / 2)} /
      P.real {ω | ComesToBefore (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) (τ r ω) x₀
        (r / 2) (2 * r)}) (𝓝[>] 0) (𝓝 (2 ^ (2 * (κ * θ) / σ ^ 2 - 1))) := by
  refine (tendsto_integral_scaleDensity_div (κ * θ) κ σ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  obtain ⟨h₁, h₂⟩ := measure_comesToBefore hB hκ hθ hσ hx₀ (half_pos hr) (half_lt_self hr)
    (by linarith : r < 2 * r) (hτ r)
  have h₃ := integral_scaleDensity_pos (a := κ * θ) (κ := κ) (σ := σ) (half_pos hr)
    (half_lt_self hr)
  have h₄ := integral_scaleDensity_pos (a := κ * θ) (κ := κ) (σ := σ) hr
    (by linarith : r < 2 * r)
  have h₅ := integral_scaleDensity_pos (a := κ * θ) (κ := κ) (σ := σ) (half_pos hr)
    (by linarith : r / 2 < 2 * r)
  rw [measureReal_def, measureReal_def, h₁, h₂, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_div_div_cancel_right₀ h₅.ne']
end TimeMonotoneODEs
