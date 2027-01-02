/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.GaussianStep
public import TimeMonotoneODEs.ForMathlib.TaylorBounds
public import TimeMonotoneODEs.Appendices.RandomArrivals.GridLines

/-!
# The lower and the upper polygons on a Brownian path, as a chain

On a Brownian path, the values of the field at the corners of the grid lines (`GridLines.lean`) are
a chain `r ↦ r + h (A / r - κ) + Z` with independent Gaussian steps `Z` of variance `σ² h`. In the
mean, one step changes `V r` by about `h (V' r (A / r - κ) + V'' r σ² / 2)`.

## Main statements

* `measure_lt_gridValue_le`: if `2 A < σ²`, a small power of `r` falls in the mean, so from a small
  value the chain comes close to `0` with a probability close to `1`.
* `measure_gridValue_le_le`: if `σ² ≤ 2 a`, then `-log r`, with a correction for large `r`, hardly
  rises in the mean for `A = a / q` and `q` close to `1`, so the chain does not come close to `0`.
* `eventually_measure_exists_gridValue_mem_le`: a bound on the probability that the chain leaves an
  interval on one side, from any function that hardly rises in the mean.

## References

* `maths/appendices/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {A κ σ X r₀ δ ρ : ℝ}

/-- One step of the chain. -/
noncomputable def gridStep (A κ h r z : ℝ) : ℝ := r + h * (A / r - κ) + z

theorem measurable_gridStep (h : ℝ) : Measurable (Function.uncurry (gridStep A κ h)) := by
  unfold gridStep Function.uncurry
  fun_prop

/-- The stopped chain is the chain at the present step, or at the step at which it left `D`. -/
theorem stoppedChain_eq (h : ℝ) (D : Set ℝ) (z : ℕ → ℝ) (n : ℕ) :
    (stoppedChain (gridStep A κ h) D r₀ z n = gridValue A κ h r₀ z n ∧
      ∀ i < n, gridValue A κ h r₀ z i ∈ D) ∨
    ∃ i ≤ n, stoppedChain (gridStep A κ h) D r₀ z n = gridValue A κ h r₀ z i ∧
      gridValue A κ h r₀ z i ∉ D := by
  induction n with
  | zero => exact Or.inl ⟨rfl, by simp⟩
  | succ n ih =>
    rcases ih with ⟨h₁, h₂⟩ | ⟨i, hi, h₁, h₂⟩
    · by_cases hD : gridValue A κ h r₀ z n ∈ D
      · refine Or.inl ⟨?_, fun i hi ↦ ?_⟩
        · rw [stoppedChain, h₁, ite_eq_left hD, gridValue, gridStep]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          exacts [h₂ i hi, hD]
      · exact Or.inr ⟨n, n.le_succ, by rw [stoppedChain, h₁, ite_eq_right hD], hD⟩
    · exact Or.inr ⟨i, hi.trans n.le_succ, by rw [stoppedChain, h₁, ite_eq_right h₂], h₂⟩

/-- From the step at which the chain leaves `D`, the stopped chain is the chain at that step. -/
theorem stoppedChain_eq_of_notMem (h : ℝ) {D : Set ℝ} {z : ℕ → ℝ} {n m : ℕ}
    (hlt : ∀ i < n, gridValue A κ h r₀ z i ∈ D) (hn : gridValue A κ h r₀ z n ∉ D) (hnm : n ≤ m) :
    stoppedChain (gridStep A κ h) D r₀ z m = gridValue A κ h r₀ z n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rcases stoppedChain_eq (A := A) (κ := κ) (r₀ := r₀) h D z n with ⟨h₁, -⟩ | ⟨i, hi, h₁, h₂⟩
    · exact h₁
    · rcases hi.lt_or_eq with hi | rfl
      exacts [absurd (hlt i hi) h₂, h₁]
  | succ m _ ih => rw [stoppedChain, ih, ite_eq_right hn]

/-- The mean of `V` after one step, uniformly on `D`, on every fine grid. -/
theorem eventually_step_le (hσ : 0 < σ) (hX : 0 < X) {D : Set ℝ} {V α β : ℝ → ℝ} {K l ε : ℝ}
    (hε : 0 < ε) (hV₀ : ∀ x, 0 ≤ V x) (hα : ∀ r ∈ D, |α r| ≤ K) (hβ : ∀ r ∈ D, |β r| ≤ K)
    (hb : ∀ r ∈ D, |A / r - κ| ≤ K)
    (hV : ∀ r ∈ D, ∀ s, V (r + s) ≤ V r + α r * s + β r * s ^ 2 + K * |s| ^ 3)
    (hl : ∀ r ∈ D, α r * (A / r - κ) + β r * σ ^ 2 ≤ l) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ D, 0 ≤ V r + X / m * (l + ε) ∧
      ∫⁻ z, ENNReal.ofReal (V (gridStep A κ (X / m) r z))
        ∂gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2) ≤ ENNReal.ofReal (V r + X / m * (l + ε)) := by
  have hlim : Tendsto (fun m : ℕ ↦ X / m) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat X
  have hrest : Tendsto (fun m : ℕ ↦ K ^ 3 * (X / m) + 4 * K * ((X / m) ^ 2 * K ^ 3 +
      σ ^ 3 * √(X / m) * gaussianThird)) atTop (𝓝 0) := by
    have : Continuous fun h : ℝ ↦ K ^ 3 * h + 4 * K * (h ^ 2 * K ^ 3 +
      σ ^ 3 * √h * gaussianThird) := by fun_prop
    have h₀ := (this.tendsto 0).comp hlim
    simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h₀
    exact h₀
  filter_upwards [hrest.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with m hm hm₀ r hr
  obtain ⟨h, hh⟩ : ∃ h, h = X / m := ⟨_, rfl⟩
  have hh₀ : 0 < h := hh ▸ div_pos hX (by exact_mod_cast hm₀)
  rw [← hh] at hm ⊢
  have hK : 0 ≤ K := (abs_nonneg _).trans (hα r hr)
  have hc : ((σ * √h).toNNReal : ℝ) = σ * √h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨h₁, h₂⟩ := lintegral_gaussian_step_le (h * (A / r - κ)) (σ * √h).toNNReal hK hV₀ (hV r hr)
  rw [hc] at h₁ h₂
  have hle : V r + α r * (h * (A / r - κ)) + β r * ((h * (A / r - κ)) ^ 2 + (σ * √h) ^ 2) +
      4 * K * (|h * (A / r - κ)| ^ 3 + (σ * √h) ^ 3 * gaussianThird) ≤ V r + h * (l + ε) := by
    have hs : √h ^ 2 = h := Real.sq_sqrt hh₀.le
    have hB : (A / r - κ) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]
      gcongr
      exact hb r hr
    have h₃ : β r * (h * (A / r - κ)) ^ 2 ≤ h * (K ^ 3 * h) := by
      calc β r * (h * (A / r - κ)) ^ 2 ≤ K * (h * (A / r - κ)) ^ 2 := by
            gcongr
            exact (le_abs_self _).trans (hβ r hr)
        _ = K * h ^ 2 * (A / r - κ) ^ 2 := by ring
        _ ≤ K * h ^ 2 * K ^ 2 := by gcongr
        _ = _ := by ring
    have h₄ : |h * (A / r - κ)| ^ 3 ≤ h * (h ^ 2 * K ^ 3) := by
      rw [abs_mul, abs_of_pos hh₀]
      calc (h * |A / r - κ|) ^ 3 ≤ (h * K) ^ 3 := by gcongr; exact hb r hr
        _ = _ := by ring
    have h₅ : (σ * √h) ^ 3 = h * (σ ^ 3 * √h) := by
      calc (σ * √h) ^ 3 = √h ^ 2 * (σ ^ 3 * √h) := by ring
        _ = _ := by rw [hs]
    have h₆ : (σ * √h) ^ 2 = h * σ ^ 2 := by rw [mul_pow, hs, mul_comm]
    have h₇ := mul_le_mul_of_nonneg_left (hl r hr) hh₀.le
    have h₈ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 4 * K)
    have h₉ := mul_lt_mul_of_pos_left hm hh₀
    rw [h₅, h₆]
    linarith
  exact ⟨h₁.trans hle, h₂.trans (ENNReal.ofReal_le_ofReal hle)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Below Feller's threshold.** If `2 A < σ²`, then from a small value `r₀` the chain falls below
each `δ > 0` within the levels `X`, except with a probability of order `r₀ ^ p`. -/
theorem measure_lt_gridValue_le (hA : 0 < A) (hσ : 0 < σ) (hX : 0 < X) (hF : 2 * A < σ ^ 2)
    {c : ℝ} (hc : 0 ≤ c) : ∃ p : ℝ, 0 < p ∧ ∃ K > 0, ∀ κ ≥ -c, ∀ r₀ > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∀ Z : ℕ → Ω → ℝ, iIndepFun Z P →
        (∀ n, HasLaw (Z n) (gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2)) P) →
        P {ω | ∀ n ≤ m, δ < gridValue A κ (X / m) r₀ (Z · ω) n} ≤ ENNReal.ofReal (K * r₀ ^ p) := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = (1 - 2 * A / σ ^ 2) / 2 := ⟨_, rfl⟩
  have hσ₂ : 0 < σ ^ 2 := by positivity
  have hp : 0 < p := by
    rw [hpdef]
    linarith [(div_lt_one hσ₂).mpr hF]
  have hp₁ : p < 1 := by
    rw [hpdef]
    linarith [div_pos (by linarith : 0 < 2 * A) hσ₂]
  have hAp : A = σ ^ 2 / 2 * (1 - 2 * p) := by
    rw [hpdef]
    field_simp
    ring
  obtain ⟨a, ha⟩ : ∃ a, a = p ^ 2 * σ ^ 2 / 8 := ⟨_, rfl⟩
  have ha₀ : 0 < a := by rw [ha]; positivity
  -- below the height `ρ`, the drift `c` does not matter
  obtain ⟨ρ, hρ₀, hρ₁, hρc⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ p * c * ρ ≤ 2 * a := by
    refine ⟨min 1 (2 * a / (p * c + 1)), by positivity, min_le_left _ _, ?_⟩
    calc p * c * min 1 (2 * a / (p * c + 1)) ≤ (p * c + 1) * (2 * a / (p * c + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = 2 * a := mul_div_cancel₀ _ (by positivity)
  refine ⟨p, hp, 1 / ρ ^ p + 1 / (X * a), by positivity, fun κ hκ r₀ hr₀ δ hδ ↦ ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 20 * (1 / δ + 1 / δ ^ 2 + 1 / δ ^ 3) + A / δ + |κ| := ⟨_, rfl⟩
  have hd₁ : 0 < 1 / δ := by positivity
  have hd₂ : 0 < 1 / δ ^ 2 := by positivity
  have hd₃ : 0 < 1 / δ ^ 3 := by positivity
  have hAδ : 0 < A / δ := by positivity
  have hκ₀ : 0 ≤ |κ| := abs_nonneg κ
  have hrp : ∀ r ∈ Ioo δ ρ, 0 < r ^ p ∧ r ^ p ≤ 1 := fun r hr ↦
    ⟨Real.rpow_pos_of_pos (hδ.trans hr.1) p,
      Real.rpow_le_one (hδ.trans hr.1).le (hr.2.le.trans hρ₁) hp.le⟩
  have hdiv : ∀ r ∈ Ioo δ ρ, ∀ j : ℕ, r ^ p / r ^ j ≤ 1 / δ ^ j := fun r hr j ↦
    div_le_div₀ zero_le_one (hrp r hr).2 (by positivity) (by gcongr; exact hr.1.le)
  have hstep := eventually_step_le (A := A) (κ := κ) (D := Ioo δ ρ) (V := fun x ↦ max x 0 ^ p)
    (α := fun r ↦ p * r ^ p / r) (β := fun r ↦ -(p * (1 - p) / 2 * r ^ p / r ^ 2)) (K := K)
    (l := -(2 * a)) hσ hX ha₀ (fun x ↦ by positivity)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ.trans hr.1
      have h₁ := hdiv r hr 1
      rw [pow_one, pow_one] at h₁
      have h₂ : 0 < r ^ p / r := div_pos (hrp r hr).1 hr₀
      rw [abs_of_nonneg (by positivity), mul_div_assoc]
      nlinarith)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ.trans hr.1
      have h₁ := hdiv r hr 2
      have h₂ : 0 < r ^ p / r ^ 2 := div_pos (hrp r hr).1 (by positivity)
      have h₃ : 0 ≤ p * (1 - p) / 2 := by nlinarith
      have h₄ : p * (1 - p) / 2 ≤ 1 := by nlinarith
      rw [abs_neg, abs_of_nonneg (by rw [mul_div_assoc]; positivity), mul_div_assoc]
      nlinarith)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ.trans hr.1
      have h₁ : A / r ≤ A / δ := by gcongr; exact hr.1.le
      have h₂ : 0 < A / r := by positivity
      exact abs_le.mpr ⟨by linarith [le_abs_self κ, neg_abs_le κ],
        by linarith [le_abs_self κ, neg_abs_le κ]⟩)
    (fun r hr s ↦ by
      have hr₀ : 0 < r := hδ.trans hr.1
      have h₁ := hdiv r hr 3
      rw [max_eq_left hr₀.le]
      refine (rpow_add_le hp hp₁ hr₀ s).trans ?_
      gcongr
      rw [mul_div_assoc]
      linarith)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ.trans hr.1
      have h₁ : 1 ≤ r ^ p / r ^ 2 := by
        rw [one_le_div (by positivity), ← Real.rpow_natCast r 2]
        exact Real.rpow_le_rpow_of_exponent_ge hr₀ (hr.2.le.trans hρ₁) (by push_cast; linarith)
      have h₂ : p * r ^ p / r * (A / r - κ) + -(p * (1 - p) / 2 * r ^ p / r ^ 2) * σ ^ 2 =
          -(4 * a) * (r ^ p / r ^ 2) - p * κ * r * (r ^ p / r ^ 2) := by
        rw [ha, hAp]
        field_simp
        ring
      have h₃ : -(p * κ * r) ≤ 2 * a := by
        refine le_trans ?_ hρc
        have h₄ : p * (-κ) * r ≤ p * c * r := by
          gcongr
          linarith
        have h₅ : p * c * r ≤ p * c * ρ := by
          gcongr
          exact hr.2.le
        linarith
      rw [h₂]
      nlinarith [mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans h₁)])
  filter_upwards [hstep, eventually_gt_atTop 0] with m hm hm₀ Z hZ hlaw
  have hm₀' : (0 : ℝ) < m := by exact_mod_cast hm₀
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ≥0∞, U = fun x ↦ ENNReal.ofReal (max x 0 ^ p) := ⟨_, rfl⟩
  have hUm : Measurable U := by
    rw [hU]
    fun_prop
  have hh₀ : 0 < X / m := by positivity
  have hsum := lintegral_stoppedChain_le (r₀ := r₀) hZ hlaw (measurable_gridStep (X / m))
    (measurableSet_Ioo (a := δ) (b := ρ)) hUm (a := ENNReal.ofReal (X / m * a)) (b := 0)
    (fun r hr ↦ by
      obtain ⟨h₁, h₂⟩ := hm r hr
      rw [hU, add_zero]
      refine (add_le_add_left h₂ _).trans ?_
      rw [← ENNReal.ofReal_add h₁ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)) m
  obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ, S = fun ω ↦
    stoppedChain (gridStep A κ (X / m)) (Ioo δ ρ) r₀ (Z · ω) m := ⟨_, rfl⟩
  have hSm : AEMeasurable S P := by
    obtain ⟨F, hF, hFz⟩ := exists_measurable_stoppedChain
      (measurable_gridStep (A := A) (κ := κ) (X / m)) (measurableSet_Ioo (a := δ) (b := ρ)) r₀ m
    simp only [hS, hFz]
    exact hF.comp_aemeasurable (.of_eval fun i ↦ (hlaw i).aemeasurable)
  have hUr : U r₀ = ENNReal.ofReal (r₀ ^ p) := by rw [hU]; simp only [max_eq_left hr₀.le]
  rw [mul_zero, add_zero, hUr] at hsum
  have hin : P {ω | S ω ∈ Ioo δ ρ} ≤ ENNReal.ofReal (1 / (X * a) * r₀ ^ p) := by
    have h₁ : ENNReal.ofReal (X * a) * P {ω | S ω ∈ Ioo δ ρ} ≤ ENNReal.ofReal (r₀ ^ p) := by
      refine le_trans (le_of_eq ?_) (le_add_self.trans hsum)
      rw [hS, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm₀'.le]
      congr 2
      field_simp
    rw [one_div, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (by simp)] at h₁
    rwa [mul_comm, ← div_eq_mul_inv]
  have hout : P {ω | ρ ≤ S ω} ≤ ENNReal.ofReal (1 / ρ ^ p * r₀ ^ p) := by
    have h₁ : ENNReal.ofReal (ρ ^ p) * P {ω | ρ ≤ S ω} ≤ ENNReal.ofReal (r₀ ^ p) := by
      refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ (hUm.comp_aemeasurable hSm)
        (ENNReal.ofReal (ρ ^ p))).trans ((le_of_eq (by rw [hS]; rfl)).trans
          (le_self_add.trans hsum)))
      gcongr
      intro hω
      simp only [Function.comp, hU]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [max_eq_left (hρ₀.le.trans hω)]
      exact Real.rpow_le_rpow hρ₀.le hω hp.le
    rw [one_div, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (by simp)] at h₁
    rwa [mul_comm, ← div_eq_mul_inv]
  calc P {ω | ∀ n ≤ m, δ < gridValue A κ (X / m) r₀ (Z · ω) n}
      ≤ P ({ω | ρ ≤ S ω} ∪ {ω | S ω ∈ Ioo δ ρ}) := measure_mono fun ω hω ↦ by
        have : δ < S ω := by
          simp only [hS]
          rcases stoppedChain_eq (A := A) (κ := κ) (r₀ := r₀) (X / m) (Ioo δ ρ) (Z · ω) m with
            ⟨h₁, -⟩ | ⟨i, hi, h₁, -⟩
          · rw [h₁]; exact hω m le_rfl
          · rw [h₁]; exact hω i hi
        exact (le_or_gt ρ (S ω)).imp id fun h ↦ ⟨this, h⟩
    _ ≤ ENNReal.ofReal (1 / ρ ^ p * r₀ ^ p) + ENNReal.ofReal (1 / (X * a) * r₀ ^ p) :=
        (measure_union_le _ _).trans (add_le_add hout hin)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **At or above Feller's threshold.** If `σ² ≤ 2 a`, then for a small `δ > 0` and a ratio `q`
close to `1` the chain with `A = a / q` hardly ever falls to `δ` within the levels `X`. -/
theorem measure_gridValue_le_le {a η : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hσ : 0 < σ) (hX : 0 < X)
    (hF : σ ^ 2 ≤ 2 * a) (hr₀ : 0 < r₀) (hη : 0 < η) : ∃ δ > 0, ∃ q > 1, ∀ᶠ m : ℕ in atTop,
      ∀ Z : ℕ → Ω → ℝ, iIndepFun Z P →
        (∀ n, HasLaw (Z n) (gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2)) P) →
        P {ω | ∃ n ≤ m, gridValue (a / q) κ (X / m) r₀ (Z · ω) n ≤ δ} ≤ ENNReal.ofReal η := by
  -- the function `V x = -log x + (x - e)² + e + 1` is large near `0` and near infinity
  obtain ⟨e, he⟩ : ∃ e, e = κ / a := ⟨_, rfl⟩
  have he₀ : 0 < e := he ▸ div_pos hκ ha
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + 2 * a + 2 * e * κ + σ ^ 2 := ⟨_, rfl⟩
  have hl₀ : 0 < l := by rw [hl]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = max 0 (-Real.log r₀ + (r₀ - e) ^ 2 + e + 1) + X * (l + 1) := ⟨_, rfl⟩
  have hB₀ : 0 < B := by rw [hB]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 2) (min (r₀ / 2) (Real.exp (-(B / η)))) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδ₁ : δ ≤ 1 / 2 := hδ ▸ min_le_left _ _
  have hδr : δ ≤ r₀ / 2 := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨L, hL⟩ : ∃ L, L = -Real.log δ := ⟨_, rfl⟩
  have hLB : B / η ≤ L := by
    have := Real.log_le_log hδ₀ (hδ ▸ (min_le_right _ _).trans (min_le_right _ _))
    rw [Real.log_exp] at this
    linarith
  have hL₀ : 0 < L := (div_pos hB₀ hη).trans_le hLB
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = e + 1 + L := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, V = fun x ↦
    -Real.log (max x (δ / 2)) + (x - e) ^ 2 + e + 1 := ⟨_, rfl⟩
  have hlogle : ∀ x, -(|x| + δ / 2) + 1 ≤ -Real.log (max x (δ / 2)) := fun x ↦ by
    have h₁ := Real.log_le_sub_one_of_pos ((half_pos hδ₀).trans_le (le_max_right x (δ / 2)))
    have h₂ : max x (δ / 2) ≤ |x| + δ / 2 :=
      max_le (by linarith [le_abs_self x]) (by linarith [abs_nonneg x])
    linarith
  have hV₀ : ∀ x, 0 ≤ V x := fun x ↦ by
    have h₁ : |x| ≤ |x - e| + e := by
      have := abs_add_le (x - e) e
      rwa [sub_add_cancel, abs_of_pos he₀] at this
    rw [hV]
    simp only
    nlinarith [hlogle x, sq_abs (x - e), sq_nonneg (|x - e| - 1 / 2)]
  -- outside `(δ, ρ)` it is at least `L`
  have hVout : ∀ x, x ∉ Ioo δ ρ → L ≤ V x := fun x hx ↦ by
    rw [hV]
    simp only
    rcases le_or_gt x δ with h | h
    · have : Real.log (max x (δ / 2)) ≤ Real.log δ :=
        Real.log_le_log ((half_pos hδ₀).trans_le (le_max_right _ _)) (max_le h (by linarith))
      nlinarith [sq_nonneg (x - e)]
    · have hxρ : ρ ≤ x := by
        by_contra hcon
        exact hx ⟨h, not_le.mp hcon⟩
      have h₁ := hlogle x
      rw [abs_of_pos (hδ₀.trans h)] at h₁
      nlinarith [mul_nonneg (by linarith : 0 ≤ x - e - 1 - L) (by linarith : 0 ≤ x - e)]
  obtain ⟨q, hq, hqδ⟩ : ∃ q > 1, a - a / q ≤ δ ^ 2 ∧ a / 2 ≤ a / q := by
    refine ⟨1 + min 1 (δ ^ 2 / a), by linarith [lt_min zero_lt_one (by positivity : 0 < δ ^ 2 / a)],
      ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, u = min 1 (δ ^ 2 / a) := ⟨_, rfl⟩
    have hu₀ : 0 < u := hu ▸ lt_min zero_lt_one (by positivity)
    have hu₁ : u ≤ 1 := hu ▸ min_le_left _ _
    have hu₂ : a * u ≤ δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hu ▸ min_le_right _ _ : u ≤ δ ^ 2 / a) ha.le
      rwa [mul_div_cancel₀ _ ha.ne'] at this
    rw [← hu]
    constructor
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg δ]
    · gcongr
      linarith
  have hq₀ : 0 < q := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = a / q := ⟨_, rfl⟩
  have hA₀ : 0 < A := hA ▸ div_pos ha hq₀
  have hAa : A ≤ a := hA ▸ div_le_self ha.le hq.le
  rw [← hA] at hqδ
  refine ⟨δ, hδ₀, q, hq, ?_⟩
  rw [← hA]
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / δ + 1 / δ ^ 2 + 1 + 2 * (ρ + e) + A / δ + κ +
      (12 - 8 * Real.log (δ / 2 / ρ)) / δ ^ 3 := ⟨_, rfl⟩
  have hlogρ : Real.log (δ / 2 / ρ) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one hρ₀, hρ]
    linarith
  have hk₁ : 0 < 1 / δ := by positivity
  have hk₂ : 0 < 1 / δ ^ 2 := by positivity
  have hk₃ : 0 < A / δ := by positivity
  have hk₄ : 0 ≤ (12 - 8 * Real.log (δ / 2 / ρ)) / δ ^ 3 :=
    div_nonneg (by linarith) (by positivity)
  have hstep := eventually_step_le (A := A) (κ := κ) (D := Ioo δ ρ) (V := V)
    (α := fun r ↦ -1 / r + 2 * (r - e)) (β := fun r ↦ 1 / (2 * r ^ 2) + 1) (K := K) (l := l)
    hσ hX one_pos hV₀
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ₀.trans hr.1
      have h₁ : 1 / r ≤ 1 / δ := by gcongr; exact hr.1.le
      have h₂ : 0 < 1 / r := by positivity
      rw [neg_div]
      exact abs_le.mpr ⟨by linarith, by linarith [hr.2]⟩)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ₀.trans hr.1
      have h₁ : 1 / (2 * r ^ 2) ≤ 1 / δ ^ 2 := by
        have : δ ^ 2 ≤ r ^ 2 := by gcongr; exact hr.1.le
        gcongr
        nlinarith
      rw [abs_of_pos (by positivity)]
      linarith)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ₀.trans hr.1
      have h₁ : A / r ≤ A / δ := by gcongr; exact hr.1.le
      have h₂ : 0 < A / r := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun r hr s ↦ by
      have hr₀ : 0 < r := hδ₀.trans hr.1
      have h₁ := neg_log_add_le (half_pos hδ₀) (by linarith [hr.1] : 2 * (δ / 2) ≤ r) s
      have h₂ : (12 - 8 * Real.log (δ / 2 / r)) / r ^ 3 ≤ K := by
        have h₃ : Real.log (δ / 2 / ρ) ≤ Real.log (δ / 2 / r) :=
          Real.log_le_log (by positivity) (by gcongr; exact hr.2.le)
        have h₄ : (12 - 8 * Real.log (δ / 2 / r)) / r ^ 3 ≤
            (12 - 8 * Real.log (δ / 2 / ρ)) / δ ^ 3 :=
          div_le_div₀ (by linarith) (by linarith) (by positivity) (by gcongr; exact hr.1.le)
        linarith
      have h₅ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ |s| ^ 3)
      rw [hV]
      simp only
      rw [max_eq_left (by linarith [hr.1] : δ / 2 ≤ r)]
      linarith)
    (fun r hr ↦ by
      have hr₀ : 0 < r := hδ₀.trans hr.1
      have h₁ : (σ ^ 2 / 2 - A) / r ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : δ ^ 2 ≤ r ^ 2 := by gcongr; exact hr.1.le
        linarith [hqδ.1]
      have h₂ : (κ - 2 * e * A) / r ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ hr₀.le
        have : e * a = κ := by rw [he]; field_simp
        nlinarith [hqδ.2]
      have h₃ : (-1 / r + 2 * (r - e)) * (A / r - κ) + (1 / (2 * r ^ 2) + 1) * σ ^ 2 =
          (σ ^ 2 / 2 - A) / r ^ 2 + (κ - 2 * e * A) / r + 2 * A - 2 * r * κ + 2 * e * κ +
            σ ^ 2 := by
        field_simp
        ring
      rw [h₃, hl]
      linarith [mul_pos hr₀ hκ])
  filter_upwards [hstep, eventually_gt_atTop 0] with m hm hm₀ Z hZ hlaw
  have hm₀' : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hh₀ : 0 < X / m := by positivity
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ≥0∞, U = fun x ↦ ENNReal.ofReal (V x) := ⟨_, rfl⟩
  have hUm : Measurable U := by
    rw [hU, hV]
    fun_prop
  have hsum := lintegral_stoppedChain_le (r₀ := r₀) hZ hlaw (measurable_gridStep (X / m))
    (measurableSet_Ioo (a := δ) (b := ρ)) hUm (a := 0) (b := ENNReal.ofReal (X / m * (l + 1)))
    (fun r hr ↦ by
      rw [hU, add_zero, ← ENNReal.ofReal_add (hV₀ r) (by positivity)]
      exact (hm r hr).2) m
  obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ, S = fun ω ↦
    stoppedChain (gridStep A κ (X / m)) (Ioo δ ρ) r₀ (Z · ω) m := ⟨_, rfl⟩
  have hSm : AEMeasurable S P := by
    obtain ⟨F, hF, hFz⟩ := exists_measurable_stoppedChain
      (measurable_gridStep (A := A) (κ := κ) (X / m)) (measurableSet_Ioo (a := δ) (b := ρ)) r₀ m
    simp only [hS, hFz]
    exact hF.comp_aemeasurable (.of_eval fun i ↦ (hlaw i).aemeasurable)
  have hmean : ∫⁻ ω, U (S ω) ∂P ≤ ENNReal.ofReal B := by
    rw [mul_zero, zero_mul, add_zero] at hsum
    refine (le_of_eq (by rw [hS])).trans (hsum.trans ?_)
    rw [hU, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm₀'.le,
      ← ENNReal.ofReal_add (hV₀ _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : (m : ℝ) * (X / m * (l + 1)) = X * (l + 1) := by field_simp
    have h₂ : V r₀ = -Real.log r₀ + (r₀ - e) ^ 2 + e + 1 := by
      rw [hV]
      simp only
      rw [max_eq_left (by linarith)]
    rw [h₁, h₂, hB]
    linarith [le_max_right 0 (-Real.log r₀ + (r₀ - e) ^ 2 + e + 1)]
  have hmark : ENNReal.ofReal L * P {ω | S ω ∉ Ioo δ ρ} ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ (hUm.comp_aemeasurable hSm)
      (ENNReal.ofReal L)).trans hmean)
    gcongr
    intro hω
    simp only [Function.comp, hU]
    exact ENNReal.ofReal_le_ofReal (hVout _ hω)
  calc P {ω | ∃ n ≤ m, gridValue A κ (X / m) r₀ (Z · ω) n ≤ δ} ≤ P {ω | S ω ∉ Ioo δ ρ} := by
        refine measure_mono fun ω ⟨n, hn, hle⟩ ↦ ?_
        simp only [mem_ofPred_eq, hS]
        rcases stoppedChain_eq (A := A) (κ := κ) (r₀ := r₀) (X / m) (Ioo δ ρ) (Z · ω) m with
          ⟨h₁, h₂⟩ | ⟨i, hi, h₁, h₂⟩
        · rcases hn.lt_or_eq with h | rfl
          · exact absurd (h₂ n h).1 (not_lt.mpr hle)
          · rw [h₁]
            exact fun h ↦ absurd h.1 (not_lt.mpr hle)
        · rwa [h₁]
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal L := by
        rw [mul_comm] at hmark
        exact (ENNReal.le_div_iff_mul_le (by simp [hL₀]) (by simp)).mpr hmark
    _ ≤ ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_div_of_pos hL₀]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hL₀]
        rw [div_le_iff₀ hη] at hLB
        linarith

/-- If one step of the chain from `D` raises the mean of `V` by at most `l X / m`, then the chain
leaves `D` for a set where `V ≥ L`, within `m` steps, with probability at most
`(V r₀ + X l) / L`. -/
theorem measure_exists_gridValue_mem_le (hX : 0 < X) {m : ℕ} (hm : 0 < m) {D S : Set ℝ}
    (hD : MeasurableSet D) {V : ℝ → ℝ} (hVm : Measurable V) (hV₀ : ∀ x, 0 ≤ V x) {L l : ℝ}
    (hL : 0 < L) (hl : 0 ≤ l) (hS : ∀ x ∈ S, x ∉ D ∧ L ≤ V x)
    (hstep : ∀ r ∈ D, ∫⁻ z, ENNReal.ofReal (V (gridStep A κ (X / m) r z))
      ∂gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2) ≤ ENNReal.ofReal (V r + X / m * l))
    {Z : ℕ → Ω → ℝ} (hZ : iIndepFun Z P)
    (hlaw : ∀ n, HasLaw (Z n) (gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2)) P) :
    P {ω | ∃ n ≤ m, gridValue A κ (X / m) r₀ (Z · ω) n ∈ S ∧
      ∀ i < n, gridValue A κ (X / m) r₀ (Z · ω) i ∈ D} ≤ ENNReal.ofReal ((V r₀ + X * l) / L) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hUm : Measurable fun x ↦ ENNReal.ofReal (V x) := hVm.ennreal_ofReal
  have hsum := lintegral_stoppedChain_le (r₀ := r₀) hZ hlaw (measurable_gridStep (X / m)) hD hUm
    (a := 0) (b := ENNReal.ofReal (X / m * l)) (fun r hr ↦ by
      rw [add_zero, ← ENNReal.ofReal_add (hV₀ r) (by positivity)]
      exact hstep r hr) m
  obtain ⟨Y, hY⟩ : ∃ Y : Ω → ℝ, Y = fun ω ↦
    stoppedChain (gridStep A κ (X / m)) D r₀ (Z · ω) m := ⟨_, rfl⟩
  have hYm : AEMeasurable Y P := by
    obtain ⟨F, hF, hFz⟩ := exists_measurable_stoppedChain
      (measurable_gridStep (A := A) (κ := κ) (X / m)) hD r₀ m
    simp only [hY, hFz]
    exact hF.comp_aemeasurable (.of_eval fun i ↦ (hlaw i).aemeasurable)
  have hmean : ∫⁻ ω, ENNReal.ofReal (V (Y ω)) ∂P ≤ ENNReal.ofReal (V r₀ + X * l) := by
    rw [mul_zero, zero_mul, add_zero] at hsum
    refine (le_of_eq (by rw [hY])).trans (hsum.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm₀.le,
      ← ENNReal.ofReal_add (hV₀ _) (by positivity)]
    congr 2
    field_simp
  have hmark := (mul_meas_ge_le_lintegral₀ (hUm.comp_aemeasurable hYm)
    (ENNReal.ofReal L)).trans hmean
  rw [ENNReal.ofReal_div_of_pos hL, ENNReal.le_div_iff_mul_le (by simp [hL]) (by simp), mul_comm]
  refine le_trans ?_ hmark
  gcongr with ω
  rintro ⟨n, hn, hnS, hlt⟩
  -- the stopped chain is where the chain leaves `D`
  have hYn : Y ω = gridValue A κ (X / m) r₀ (Z · ω) n :=
    hY ▸ stoppedChain_eq_of_notMem (X / m) hlt (hS _ hnS).1 hn
  simp only [Function.comp, hYn]
  exact ENNReal.ofReal_le_ofReal (hS _ hnS).2
/-- **Leaving an interval on one side.** Let the drift and the noise raise the mean of `G ≥ 0` at a
rate of at most `l` in `(c, b)`. Then on every fine grid the chain leaves `(c, b)` for a set where
`G ≥ L`, within the levels `X`, with probability at most `(G r₀ + X (l + ε)) / L`. Outside the
larger interval `[c', b']`, the function `G` is held constant. -/
theorem eventually_measure_exists_gridValue_mem_le (hσ : 0 < σ) (hX : 0 < X)
    {G G₁ G₂ G₃ : ℝ → ℝ} {c' c b b' : ℝ} (hc' : 0 < c') (hc : c' < c) (hb : b < b')
    (h₁ : ∀ x ∈ Icc c' b', HasDerivAt G (G₁ x) x) (h₂ : ∀ x ∈ Icc c' b', HasDerivAt G₁ (G₂ x) x)
    (h₃ : ∀ x ∈ Icc c' b', HasDerivAt G₂ (G₃ x) x) (hG₃ : ContinuousOn G₃ (Icc c' b'))
    (hG₀ : ∀ x ∈ Icc c' b', 0 ≤ G x) (hr₀ : r₀ ∈ Ioo c b) {L l ε : ℝ} (hL : 0 < L) (hl₀ : 0 ≤ l)
    (hε : 0 < ε) (hl : ∀ r ∈ Ioo c b, G₁ r * (A / r - κ) + G₂ r / 2 * σ ^ 2 ≤ l) {S : Set ℝ}
    (hS : ∀ x ∈ S, x ∉ Ioo c b ∧ L ≤ G (max c' (min x b'))) :
    ∀ᶠ m : ℕ in atTop, ∀ Z : ℕ → Ω → ℝ, iIndepFun Z P →
      (∀ n, HasLaw (Z n) (gaussianReal 0 ((σ * √(X / m)).toNNReal ^ 2)) P) →
      P {ω | ∃ n ≤ m, gridValue A κ (X / m) r₀ (Z · ω) n ∈ S ∧
        ∀ i < n, gridValue A κ (X / m) r₀ (Z · ω) i ∈ Ioo c b} ≤
          ENNReal.ofReal ((G r₀ + X * (l + ε)) / L) := by
  have hcb : c < b := hr₀.1.trans hr₀.2
  have hcb' : c' ≤ b' := (hc.trans (hcb.trans hb)).le
  have hclamp : ∀ x, max c' (min x b') ∈ Icc c' b' := fun x ↦
    ⟨le_max_left _ _, max_le hcb' (min_le_right _ _)⟩
  have hin : ∀ r ∈ Ioo c b, max c' (min r b') = r := fun r hr ↦ by
    rw [min_eq_left (hr.2.trans hb).le, max_eq_right (hc.trans hr.1).le]
  obtain ⟨K₁, hK₁⟩ := exists_clamp_add_le hc hb h₁ h₂ h₃ hG₃
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := c) (b := b)).exists_bound_of_continuousOn
    (f := fun r ↦ A / r - κ)
    ((continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc c b) ↦
      ((hc'.trans hc).trans_le hr.1).ne').sub continuousOn_const)
  have hstep := eventually_step_le (A := A) (κ := κ) (D := Ioo c b)
    (V := fun x ↦ G (max c' (min x b'))) (α := G₁) (β := fun r ↦ G₂ r / 2) (K := max K₁ K₂)
    (l := l) hσ hX hε (fun x ↦ hG₀ _ (hclamp x))
    (fun r hr ↦ (hK₁ r (Ioo_subset_Icc_self hr)).1.trans (le_max_left _ _))
    (fun r hr ↦ (hK₁ r (Ioo_subset_Icc_self hr)).2.1.trans (le_max_left _ _))
    (fun r hr ↦ (hK₂ r (Ioo_subset_Icc_self hr)).trans (le_max_right _ _))
    (fun r hr s ↦ by
      rw [hin r hr]
      refine ((hK₁ r (Ioo_subset_Icc_self hr)).2.2 s).trans ?_
      gcongr
      exact le_max_left _ _) hl
  have hVc : Continuous fun x ↦ G (max c' (min x b')) :=
    ContinuousOn.comp_continuous (fun x hx ↦ (h₁ x hx).continuousAt.continuousWithinAt)
      (by fun_prop) hclamp
  filter_upwards [hstep, eventually_gt_atTop 0] with m hm hm₀ Z hZ hlaw
  have h := measure_exists_gridValue_mem_le (r₀ := r₀) hX hm₀ measurableSet_Ioo hVc.measurable
    (fun x ↦ hG₀ _ (hclamp x)) hL (by linarith : 0 ≤ l + ε) hS (fun r hr ↦ (hm r hr).2) hZ hlaw
  rwa [hin r₀ hr₀] at h
end TimeMonotoneODEs
