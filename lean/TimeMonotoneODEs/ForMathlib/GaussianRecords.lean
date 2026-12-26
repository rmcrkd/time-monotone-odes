/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Records of a Gaussian sequence

A sequence of `N` Gaussian variables with standard deviations of at most `V` has on average at most
`V (log (N + 1) + 2)` records by at least `1`: each raises the maximum by `1`. If each variable has
some noise of its own, a shift of this noise turns a time at which the sequence is close to its
maximum so far into such a record, so these times are few as well.

* `card_records_le`: the number of records by at least `1` is at most the maximum less the start.
* `measure_shift_le`: the cost of a shift of a standard Gaussian variable.
* `sum_measure_record_le`, `sum_measure_nearRecord_le`: the mean numbers.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The number of the `n ≤ N`, `n ≥ 1`, at which `x n` exceeds all the values before it by at least
`1`, is at most `max x - x 0`. -/
theorem card_records_le (x : ℕ → ℝ) (N : ℕ) : ∃ k ≤ N,
    ((Finset.Icc 1 N).filter fun n ↦ ∀ j < n, x j + 1 ≤ x n).card ≤ x k - x 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨k, hk, hle⟩ := ih
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by lia), Finset.filter_insert]
    split_ifs with h
    · refine ⟨N + 1, le_rfl, ?_⟩
      rw [Finset.card_insert_of_notMem (by simp)]
      push_cast
      linarith [h k (by lia)]
    · exact ⟨k, by lia, hle⟩

/-- A shift of a standard Gaussian variable: where `z ≥ -m`, the density changes by a factor of at
most `exp (a m + a ^ 2 / 2)`. -/
theorem gaussianReal_inter_Ici_le {a m : ℝ} (ha : 0 ≤ a) {s : Set ℝ} (hs : MeasurableSet s) :
    gaussianReal 0 1 (s ∩ Ici (-m)) ≤
      ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2)) * gaussianReal 0 1 ((· + a) ⁻¹' s) := by
  have hmap : gaussianReal 0 1 ((· + a) ⁻¹' s) = gaussianReal a 1 s := by
    rw [← Measure.map_apply (by fun_prop) hs, gaussianReal_map_add_const, zero_add]
  rw [hmap, gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
    ← lintegral_const_mul _ (by fun_prop)]
  calc ∫⁻ x in s ∩ Ici (-m), gaussianPDF 0 1 x
      ≤ ∫⁻ x in s ∩ Ici (-m),
          ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2)) * gaussianPDF a 1 x := by
        refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
        rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
        gcongr
        have : -m ≤ x := hx.2
        simp only [sub_zero, NNReal.coe_one, mul_one]
        nlinarith
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-- The shift of `gaussianReal_inter_Ici_le`, in the presence of an independent variable. -/
theorem measure_shift_le {E : Type*} [MeasurableSpace E] [IsProbabilityMeasure P] {U : Ω → ℝ}
    {R : Ω → E} (hU : HasLaw U (gaussianReal 0 1) P) (hR : AEMeasurable R P)
    (hUR : IndepFun U R P) {a : ℝ} (ha : 0 ≤ a) (m : ℝ) {S : Set (ℝ × E)} (hS : MeasurableSet S) :
    P {ω | (U ω, R ω) ∈ S ∧ -m ≤ U ω} ≤
      ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2)) * P {ω | (U ω + a, R ω) ∈ S} := by
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR).mpr inferInstance
  have hlaw : P.map (fun ω ↦ (U ω, R ω)) = (gaussianReal 0 1).prod (P.map R) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hR).mp hUR, hU.map_eq]
  have hS₁ : MeasurableSet (S ∩ Prod.fst ⁻¹' Ici (-m)) :=
    hS.inter (measurable_fst measurableSet_Ici)
  have hS₂ : MeasurableSet ((fun p : ℝ × E ↦ (p.1 + a, p.2)) ⁻¹' S) :=
    (by fun_prop : Measurable fun p : ℝ × E ↦ (p.1 + a, p.2)) hS
  have h₁ : P {ω | (U ω, R ω) ∈ S ∧ -m ≤ U ω} =
      ∫⁻ r, gaussianReal 0 1 ((fun u ↦ (u, r)) ⁻¹' S ∩ Ici (-m)) ∂P.map R := by
    change P ((fun ω ↦ (U ω, R ω)) ⁻¹' (S ∩ Prod.fst ⁻¹' Ici (-m))) = _
    rw [← Measure.map_apply_of_aemeasurable (hU.aemeasurable.prodMk hR) hS₁, hlaw,
      Measure.prod_apply_symm hS₁]
    rfl
  have h₂ : P {ω | (U ω + a, R ω) ∈ S} =
      ∫⁻ r, gaussianReal 0 1 ((· + a) ⁻¹' ((fun u ↦ (u, r)) ⁻¹' S)) ∂P.map R := by
    change P ((fun ω ↦ (U ω, R ω)) ⁻¹' ((fun p : ℝ × E ↦ (p.1 + a, p.2)) ⁻¹' S)) = _
    rw [← Measure.map_apply_of_aemeasurable (hU.aemeasurable.prodMk hR) hS₂, hlaw,
      Measure.prod_apply_symm hS₂]
    rfl
  rw [h₁, h₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun r ↦ gaussianReal_inter_Ici_le ha (hS.preimage (by fun_prop))

theorem memLp_two_of_hasLaw {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    MemLp X 2 P := by
  have h := memLp_id_gaussianReal (μ := 0) (v := v) 2
  rw [← hX.map_eq] at h
  exact h.comp_of_map hX.aemeasurable

/-- Jointly Gaussian variables `D i`, less their projections on a standard one, `U`, are independent
of `U`. -/
theorem indepFun_sub_covariance_mul {ι : Type*} [Finite ι] {U : Ω → ℝ} {D : ι → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ U ω, fun i ↦ D i ω)) P)
    (hU : HasLaw U (gaussianReal 0 1) P) (hUL : MemLp U 2 P) (hDL : ∀ i, MemLp (D i) 2 P) :
    IndepFun U (fun ω i ↦ D i ω - cov[D i, U; P] * U ω) P := by
  have := hG.isProbabilityMeasure
  have := Fintype.ofFinite ι
  have hG' : HasGaussianLaw
      (fun ω ↦ (fun _ : Unit ↦ U ω, fun i ↦ D i ω - cov[D i, U; P] * U ω)) P := by
    have h := hG.map ((ContinuousLinearMap.fst ℝ (Unit → ℝ) (ι → ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Unit → ℝ) (ι → ℝ) - ContinuousLinearMap.pi fun i ↦
        cov[D i, U; P] •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) () ∘L
            ContinuousLinearMap.fst ℝ (Unit → ℝ) (ι → ℝ))))
    exact h
  have hind := hG'.indepFun_of_covariance_eval (X := fun _ ↦ U) fun _ i ↦ by
    have h₁ : cov[U, U; P] = 1 := by
      rw [covariance_self hU.aemeasurable, hU.variance_eq, variance_id_gaussianReal]
      simp
    rw [covariance_fun_sub_right hUL (hDL i) (hUL.const_mul _), covariance_const_mul_right, h₁,
      covariance_comm]
    simp
  exact hind.comp (measurable_pi_apply ()) measurable_id

/-- Let `R` be independent of the standard Gaussian variable `U`, and `c i ≤ -2 / a`. Then, at the
cost of a factor, the event that `R i + c i U ≥ d i - 1` for all `i` becomes the event that it is at
least `d i + 1` for all `i`: a shift of `U` by `-a` raises every `R i + c i U` by at least `2`. -/
theorem measure_forall_sub_one_le_le_of_indepFun {ι : Type*} [Finite ι] [IsProbabilityMeasure P]
    {U : Ω → ℝ} {R : Ω → ι → ℝ} (hU : HasLaw U (gaussianReal 0 1) P) (hR : AEMeasurable R P)
    (hUR : IndepFun U R P) {a : ℝ} (ha : 0 ≤ a) {c : ι → ℝ} (hc : ∀ i, a * c i ≤ -2) (d : ι → ℝ)
    (m : ℝ) : P {ω | ∀ i, d i - 1 ≤ R ω i + c i * U ω} ≤
      ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2)) * P {ω | ∀ i, d i + 1 ≤ R ω i + c i * U ω} +
        P {ω | U ω ≤ -m} := by
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × (ι → ℝ)), S = ⋂ i, {p | d i - 1 ≤ p.2 i + c i * p.1} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := hS ▸ .iInter fun i ↦ measurableSet_le measurable_const (by fun_prop)
  have hmem : ∀ p : ℝ × (ι → ℝ), p ∈ S ↔ ∀ i, d i - 1 ≤ p.2 i + c i * p.1 := fun p ↦ by
    rw [hS, mem_iInter]; rfl
  have h₁ : P {ω | ∀ i, d i - 1 ≤ R ω i + c i * U ω} ≤
      P {ω | (U ω, R ω) ∈ S ∧ -m ≤ U ω} + P {ω | U ω ≤ -m} := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rcases le_total (U ω) (-m) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨(hmem _).mpr hω, h⟩
  have h₂ : P {ω | (U ω + a, R ω) ∈ S} ≤ P {ω | ∀ i, d i + 1 ≤ R ω i + c i * U ω} := by
    refine measure_mono fun ω hω i ↦ ?_
    have h₃ : d i - 1 ≤ R ω i + c i * (U ω + a) := (hmem _).mp hω i
    linarith [hc i]
  exact h₁.trans (add_le_add_left ((measure_shift_le hU hR hUR ha m hSm).trans
    (mul_le_mul_right h₂ _)) _)

/-- Let the Gaussian variables `D i` all have a covariance of at most `-2 / a` with a standard one,
`U`. Then, at the cost of a factor, the event that `D i ≥ d i - 1` for all `i` becomes the event
that `D i ≥ d i + 1` for all `i`. -/
theorem measure_forall_sub_one_le_le {ι : Type*} [Finite ι] {U : Ω → ℝ} {D : ι → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ U ω, fun i ↦ D i ω)) P)
    (hU : HasLaw U (gaussianReal 0 1) P) (hUL : MemLp U 2 P) (hDL : ∀ i, MemLp (D i) 2 P) {a : ℝ}
    (ha : 0 ≤ a) (hD : ∀ i, a * cov[D i, U; P] ≤ -2) (d : ι → ℝ) (m : ℝ) :
    P {ω | ∀ i, d i - 1 ≤ D i ω} ≤ ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2)) *
      P {ω | ∀ i, d i + 1 ≤ D i ω} + P {ω | U ω ≤ -m} := by
  have := hG.isProbabilityMeasure
  have hR : AEMeasurable (fun ω i ↦ D i ω - cov[D i, U; P] * U ω) P :=
    .of_eval fun i ↦ (hDL i).aemeasurable.sub (hUL.aemeasurable.const_mul _)
  have h := measure_forall_sub_one_le_le_of_indepFun hU hR
    (indepFun_sub_covariance_mul hG hU hUL hDL) ha hD d m
  simpa only [sub_add_cancel] using h

/-- Let `X k` be Gaussian with a variance of at most `V ^ 2`, up to a drift `b k` which exceeds
`b 0` by at most `β`. The mean number of the times `1, …, N` that are records by at least `1` is at
most `V (log (N + 1) + 2) + β`, as this number is at most the maximum. -/
theorem sum_measure_record_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} {V β : ℝ}
    {v : ℕ → ℝ≥0} (hV : 0 < V) (hX : ∀ k, HasLaw (X k) (gaussianReal 0 (v k)) P) {N : ℕ}
    (hv : ∀ k ≤ N, (v k : ℝ) ≤ V ^ 2) (hb : ∀ k ≤ N, b k - b 0 ≤ β) :
    ∑ n ∈ Finset.Icc 1 N, P {ω | ∀ j < n, X j ω + b j + 1 ≤ X n ω + b n} ≤
      ENNReal.ofReal (V * (Real.log (N + 1) + 2) + β) := by
  have hC : (0 : ℝ) < N + 1 := by positivity
  -- the exponential moments
  have hmgf : ∀ k ∈ Finset.range (N + 1), Integrable (fun ω ↦ Real.exp (V⁻¹ * X k ω)) P ∧
      ∫ ω, Real.exp (V⁻¹ * X k ω) ∂P ≤ 2 := fun k hk ↦ by
    refine ⟨?_, ?_⟩
    · have := integrable_exp_mul_gaussianReal (μ := 0) (v := v k) V⁻¹
      rw [← (hX k).map_eq] at this
      exact this.comp_aemeasurable (hX k).aemeasurable
    · have h : mgf (X k) P V⁻¹ = _ := mgf_gaussianReal (hX k) V⁻¹
      rw [mgf] at h
      rw [h, zero_mul, zero_add]
      have h₁ : (v k : ℝ) * V⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact hv k (by simpa [Nat.lt_succ_iff] using hk)
      calc Real.exp ((v k : ℝ) * V⁻¹ ^ 2 / 2) ≤ Real.exp (1 / 2) := by gcongr
        _ ≤ 2 := by
          rw [← Real.le_log_iff_exp_le two_pos]
          linarith [Real.log_two_gt_d9]
  have hint : ∀ k, Integrable (X k) P := fun k ↦ by
    have := (memLp_id_gaussianReal (μ := 0) (v := v k) 1).integrable le_rfl
    rw [← (hX k).map_eq] at this
    exact this.comp_aemeasurable (hX k).aemeasurable
  obtain ⟨Y, hY⟩ : ∃ Y : Ω → ℝ, Y = fun ω ↦ V * (Real.log (N + 1) +
      (∑ k ∈ Finset.range (N + 1), Real.exp (V⁻¹ * X k ω)) / (N + 1)) + β - X 0 ω := ⟨_, rfl⟩
  have hsumi := (integrable_finsetSum _ fun k hk ↦ (hmgf k hk).1).div_const ((N : ℝ) + 1)
  have hYi : Integrable Y P := by
    rw [hY]
    exact ((((integrable_const _).add hsumi).const_mul _).add (integrable_const _)).sub (hint 0)
  have hYle : ∫ ω, Y ω ∂P ≤ V * (Real.log (N + 1) + 2) + β := by
    have h₀ : ∫ ω, X 0 ω ∂P = 0 := by
      rw [(hX 0).integral_eq, integral_id_gaussianReal]
    have h₁ : Integrable (fun ω ↦ Real.log (N + 1) +
        (∑ k ∈ Finset.range (N + 1), Real.exp (V⁻¹ * X k ω)) / (N + 1)) P :=
      (integrable_const _).add hsumi
    have h₂ : Integrable (fun ω ↦ V * (Real.log (N + 1) +
        (∑ k ∈ Finset.range (N + 1), Real.exp (V⁻¹ * X k ω)) / (N + 1)) + β) P :=
      (h₁.const_mul V).add (integrable_const _)
    simp only [hY]
    rw [integral_sub h₂ (hint 0),
      integral_add (h₁.const_mul V) (integrable_const _),
      integral_const_mul, integral_add (integrable_const _) hsumi, integral_div,
      integral_finsetSum _ fun k hk ↦ (hmgf k hk).1, h₀, sub_zero]
    simp only [integral_const, probReal_univ, one_smul]
    gcongr
    rw [div_le_iff₀ hC]
    calc _ ≤ ∑ _k ∈ Finset.range (N + 1), (2 : ℝ) := Finset.sum_le_sum fun k hk ↦ (hmgf k hk).2
      _ = _ := by simp; ring
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set Ω, A = fun n ↦ {ω | ∀ j < n, X j ω + b j + 1 ≤ X n ω + b n} :=
    ⟨_, rfl⟩
  have hcard : ∀ ω, 0 ≤ Y ω ∧ ∑ n ∈ Finset.Icc 1 N, (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      ENNReal.ofReal (Y ω) := fun ω ↦ by
    obtain ⟨k, hk, hle⟩ := card_records_le (fun k ↦ X k ω + b k) N
    have h₁ : ∑ n ∈ Finset.Icc 1 N, (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
        ((Finset.Icc 1 N).filter fun n ↦ ∀ j < n, X j ω + b j + 1 ≤ X n ω + b n).card := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [hA, indicator, mem_ofPred_eq]
    have h₂ : Real.exp (V⁻¹ * X k ω) ≤ ∑ k ∈ Finset.range (N + 1), Real.exp (V⁻¹ * X k ω) :=
      Finset.single_le_sum (f := fun k ↦ Real.exp (V⁻¹ * X k ω)) (fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.mem_range.mpr (by lia))
    have h₃ := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (V⁻¹ * X k ω)) hC)
    rw [Real.log_div (Real.exp_pos _).ne' hC.ne', Real.log_exp] at h₃
    have h₄ := div_le_div_of_nonneg_right h₂ hC.le
    have h₅ : X k ω ≤ V * (Real.log (N + 1) +
        (∑ k ∈ Finset.range (N + 1), Real.exp (V⁻¹ * X k ω)) / (N + 1)) := by
      rw [← div_le_iff₀' hV, div_eq_inv_mul]
      linarith
    have h₆ : (((Finset.Icc 1 N).filter fun n ↦
        ∀ j < n, X j ω + b j + 1 ≤ X n ω + b n).card : ℝ) ≤ Y ω := by
      rw [hY]
      linarith [hb k hk]
    refine ⟨(Nat.cast_nonneg _).trans h₆, ?_⟩
    rw [h₁, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h₆
  have hAm : ∀ n, NullMeasurableSet (A n) P := fun n ↦ by
    rw [hA]
    simp only [ofPred_forall]
    exact .iInter fun j ↦ .iInter fun _ ↦ nullMeasurableSet_le
      (((hX j).aemeasurable.add_const _).add_const 1) ((hX n).aemeasurable.add_const _)
  calc _ = ∑ n ∈ Finset.Icc 1 N, P (A n) := by rw [hA]
    _ = ∫⁻ ω, ∑ n ∈ Finset.Icc 1 N, (A n).indicator (fun _ ↦ 1) ω ∂P := by
        rw [lintegral_finsetSum' _ fun n _ ↦ aemeasurable_const.indicator₀ (hAm n)]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [lintegral_indicator_const₀ (hAm n), one_mul]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P := lintegral_mono fun ω ↦ (hcard ω).2
    _ = ENNReal.ofReal (∫ ω, Y ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hYi (.of_forall fun ω ↦ (hcard ω).1)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hYle

/-- A standard Gaussian variable is at or below `-m` with probability at most
`exp (t ^ 2 / 2 - t m)`. -/
theorem measure_le_neg_le {U : Ω → ℝ} (hU : HasLaw U (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t)
    (m : ℝ) : P {ω | U ω ≤ -m} ≤ ENNReal.ofReal (Real.exp (t ^ 2 / 2 - t * m)) := by
  have : IsProbabilityMeasure P := by
    refine (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mp ?_
    rw [hU.map_eq]
    infer_instance
  have hint : Integrable (fun ω ↦ Real.exp (-t * U ω)) P := by
    have h₁ := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-t)
    rw [← hU.map_eq] at h₁
    exact h₁.comp_aemeasurable hU.aemeasurable
  have h₁ := measure_le_le_exp_mul_mgf (μ := P) (X := U) (-m) (neg_nonpos.mpr ht) hint
  rw [mgf_gaussianReal hU, ← Real.exp_add] at h₁
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h₁.trans (le_of_eq ?_))
  congr 1
  simp
  ring

/-- **Near-records of a Gaussian sequence.** Let `X k` be jointly Gaussian with variances of at most
`V ^ 2`, with a drift `b k`, and let each `X n` have some noise of its own: a standard Gaussian
variable `U n` with a covariance of at least `2 / a` with each `X n - X j`, `j < n`. Then the mean
number of the times `n ≤ N` at which the sequence is at most `1` below its maximum so far is of
order `V log N`, up to a small factor `exp (a m)`. -/
theorem sum_measure_nearRecord_le {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} {V β a t : ℝ} {v : ℕ → ℝ≥0}
    {U : ℕ → Ω → ℝ} (hV : 0 < V) (hX : ∀ k, HasLaw (X k) (gaussianReal 0 (v k)) P) {N : ℕ}
    (hv : ∀ k ≤ N, (v k : ℝ) ≤ V ^ 2) (hb : ∀ k ≤ N, b k - b 0 ≤ β)
    (hU : ∀ n, HasLaw (U n) (gaussianReal 0 1) P)
    (hG : ∀ n, IsGaussianProcess (Sum.elim (fun _ : Unit ↦ U n) X) P) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hUX : ∀ n ∈ Finset.Icc 1 N, ∀ j < n, 2 ≤ a * cov[X n - X j, U n; P]) (m : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, P {ω | ∀ j < n, X j ω + b j - 1 ≤ X n ω + b n} ≤
      ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2) * (V * (Real.log (N + 1) + 2) + β) +
        N * Real.exp (t ^ 2 / 2 - t * m)) := by
  have := (hG 0).isProbabilityMeasure
  have hβ : 0 ≤ β := by simpa using hb 0 (Nat.zero_le _)
  have hone : ∀ n ∈ Finset.Icc 1 N, P {ω | ∀ j < n, X j ω + b j - 1 ≤ X n ω + b n} ≤
      ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2)) *
        P {ω | ∀ j < n, X j ω + b j + 1 ≤ X n ω + b n} +
          ENNReal.ofReal (Real.exp (t ^ 2 / 2 - t * m)) := fun n hn ↦ by
    have hGn : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ -U n ω,
        fun j : Fin n ↦ X n ω - X j ω)) P := by
      classical
      obtain ⟨I, hI⟩ : ∃ I : Finset (Unit ⊕ ℕ), I = {Sum.inl ()} ∪
        (Finset.range (n + 1)).image Sum.inr := ⟨_, rfl⟩
      have h₀ : Sum.inl () ∈ I := by simp [hI]
      have h₁ : ∀ j ≤ n, (Sum.inr j : Unit ⊕ ℕ) ∈ I := fun j hj ↦ by simp [hI]; lia
      have h := ((hG n).hasGaussianLaw I).map
        ((ContinuousLinearMap.pi fun _ : Unit ↦ -ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : I ↦ ℝ) ⟨_, h₀⟩).prod (ContinuousLinearMap.pi fun j : Fin n ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨_, h₁ n le_rfl⟩ -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨_, h₁ j j.isLt.le⟩))
      exact h
    have hneg : HasLaw (fun ω ↦ -U n ω) (gaussianReal 0 1) P := by
      have h := gaussianReal_neg (hU n)
      rw [neg_zero] at h
      exact h
    have h := measure_forall_sub_one_le_le (U := fun ω ↦ -U n ω)
      (D := fun (j : Fin n) ω ↦ X n ω - X j ω) hGn hneg (memLp_two_of_hasLaw hneg)
      (fun j ↦ (memLp_two_of_hasLaw (hX n)).sub (memLp_two_of_hasLaw (hX j))) ha (fun j ↦ by
        have := hUX n hn j j.isLt
        rw [covariance_fun_neg_right]
        have h₂ : cov[fun ω ↦ X n ω - X j ω, fun ω ↦ U n ω; P] = cov[X n - X j, U n; P] := rfl
        rw [h₂]
        linarith) (fun j ↦ b j - b n) m
    refine (le_of_eq ?_).trans (h.trans (add_le_add (le_of_eq ?_) (measure_le_neg_le hneg ht m)))
    · congr 1
      ext ω
      exact ⟨fun h j ↦ by linarith [h j j.isLt], fun h j hj ↦ by linarith [h ⟨j, hj⟩]⟩
    · congr 2
      ext ω
      exact ⟨fun h j hj ↦ by linarith [h ⟨j, hj⟩], fun h j ↦ by linarith [h j j.isLt]⟩
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (by
      have := Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ N + 1)
      positivity)) (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  gcongr
  exact sum_measure_record_le hV hX hv hb

end TimeMonotoneODEs
