/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# One Gaussian step of a chain, and many

Two general facts, not specific to this work.

* `lintegral_gaussian_step_le`: a bound on the mean of `V (r + b + Z)`, for `Z` Gaussian, from a
  bound of Taylor type on `V` at `r`.
* `lintegral_stoppedChain_le`: a chain driven by independent noise is stopped when it leaves a set
  `D`; if in `D` each step lowers the mean of `U` by `a`, up to an error `b`, then this adds up.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TimeMonotoneODEs

section gaussian

/-- The third absolute moment of the standard Gaussian law. -/
noncomputable def gaussianThird : ℝ := ∫ z, |z| ^ 3 ∂gaussianReal 0 1

theorem gaussianThird_nonneg : 0 ≤ gaussianThird := integral_nonneg fun z ↦ by positivity

theorem integrable_abs_pow_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z ↦ |z| ^ n) (gaussianReal 0 v) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := v) n).integrable_norm_pow'

theorem integral_abs_cube_gaussianReal (c : ℝ≥0) :
    ∫ z, |z| ^ 3 ∂gaussianReal 0 (c ^ 2) = c ^ 3 * gaussianThird := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (c : ℝ)
  have hc : NNReal.mk ((c : ℝ) ^ 2) (sq_nonneg _) * 1 = c ^ 2 := by
    rw [mul_one]
    ext
    push_cast
    rfl
  rw [mul_zero, hc] at h
  rw [gaussianThird, ← integral_const_mul, ← h, integral_map (by fun_prop) (by fun_prop)]
  simp [abs_mul, mul_pow]

/-- The mean of `V (r + b + Z)`, for a Gaussian `Z` with standard deviation `c`, if `V` is below a
quadratic function at `r` up to a cubic error. -/
theorem lintegral_gaussian_step_le {V : ℝ → ℝ} {α β C r : ℝ} (b : ℝ) (c : ℝ≥0) (hC : 0 ≤ C)
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∀ s, V (r + s) ≤ V r + α * s + β * s ^ 2 + C * |s| ^ 3) :
    0 ≤ V r + α * b + β * (b ^ 2 + c ^ 2) + 4 * C * (|b| ^ 3 + c ^ 3 * gaussianThird) ∧
      ∫⁻ z, ENNReal.ofReal (V (r + b + z)) ∂gaussianReal 0 (c ^ 2) ≤ ENNReal.ofReal
        (V r + α * b + β * (b ^ 2 + c ^ 2) + 4 * C * (|b| ^ 3 + c ^ 3 * gaussianThird)) := by
  have hi₁ : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 (c ^ 2)) :=
    (memLp_id_gaussianReal (μ := 0) (v := c ^ 2) 1).integrable (by simp)
  have hi₂ : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 (c ^ 2)) := by
    simpa using integrable_abs_pow_gaussianReal (c ^ 2) 2
  have hi₃ := integrable_abs_pow_gaussianReal (c ^ 2) 3
  have hm₁ : ∫ z, z ∂gaussianReal 0 (c ^ 2) = 0 := integral_id_gaussianReal
  have hm₂ : ∫ z, z ^ 2 ∂gaussianReal 0 (c ^ 2) = c ^ 2 := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := c ^ 2)
    rw [variance_of_integral_eq_zero (by fun_prop) hm₁] at this
    simpa using this
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun z ↦ (V r + α * b + β * b ^ 2 + 4 * C * |b| ^ 3) +
      (α + 2 * β * b) * z + β * z ^ 2 + 4 * C * |z| ^ 3 := ⟨_, rfl⟩
  have hle : ∀ z, V (r + b + z) ≤ W z := fun z ↦ by
    have h₁ := hV (b + z)
    rw [← add_assoc] at h₁
    have h₂ : |b + z| ^ 3 ≤ 4 * (|b| ^ 3 + |z| ^ 3) := by
      have h₃ : |b + z| ^ 3 ≤ (|b| + |z|) ^ 3 := by gcongr; exact abs_add_le b z
      nlinarith [mul_nonneg (add_nonneg (abs_nonneg b) (abs_nonneg z)) (sq_nonneg (|b| - |z|))]
    have h₄ := mul_le_mul_of_nonneg_left h₂ hC
    rw [hW]
    simp only
    linarith
  obtain ⟨K, hK⟩ : ∃ K, K = V r + α * b + β * b ^ 2 + 4 * C * |b| ^ 3 := ⟨_, rfl⟩
  rw [← hK] at hW
  have hj₁ : Integrable (fun z : ℝ ↦ K + (α + 2 * β * b) * z) (gaussianReal 0 (c ^ 2)) :=
    (integrable_const _).add (hi₁.const_mul _)
  have hj₂ : Integrable (fun z : ℝ ↦ K + (α + 2 * β * b) * z + β * z ^ 2)
      (gaussianReal 0 (c ^ 2)) := hj₁.add (hi₂.const_mul _)
  have hWi : Integrable W (gaussianReal 0 (c ^ 2)) := hW ▸ hj₂.add (hi₃.const_mul _)
  have hWm : ∫ z, W z ∂gaussianReal 0 (c ^ 2) =
      V r + α * b + β * (b ^ 2 + c ^ 2) + 4 * C * (|b| ^ 3 + c ^ 3 * gaussianThird) := by
    rw [hW, integral_add hj₂ (hi₃.const_mul _), integral_add hj₁ (hi₂.const_mul _),
      integral_add (integrable_const _) (hi₁.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hm₁, hm₂, integral_abs_cube_gaussianReal, hK]
    simp
    ring
  rw [← hWm]
  refine ⟨integral_nonneg fun z ↦ (hV₀ _).trans (hle z), ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hWi
    (Filter.Eventually.of_forall fun z ↦ (hV₀ _).trans (hle z))]
  exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z)

end gaussian

section chain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → ℝ} {g : ℝ → ℝ → ℝ} {D : Set ℝ} {r₀ : ℝ}

open scoped Classical in
/-- The chain `r ↦ g r (z n)` from `r₀`, stopped when it is outside `D`. -/
noncomputable def stoppedChain (g : ℝ → ℝ → ℝ) (D : Set ℝ) (r₀ : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => r₀
  | n + 1 => if stoppedChain g D r₀ z n ∈ D then g (stoppedChain g D r₀ z n) (z n)
      else stoppedChain g D r₀ z n

/-- The stopped chain is a measurable function of the noise so far. -/
theorem exists_measurable_stoppedChain (hg : Measurable (Function.uncurry g))
    (hD : MeasurableSet D) (r₀ : ℝ) (n : ℕ) :
    ∃ F : (Finset.range n → ℝ) → ℝ, Measurable F ∧
      ∀ z : ℕ → ℝ, stoppedChain g D r₀ z n = F fun i ↦ z i := by
  classical
  induction n with
  | zero => exact ⟨fun _ ↦ r₀, measurable_const, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨F, hF, hFz⟩ := ih
    obtain ⟨G, hGdef⟩ : ∃ G : (Finset.range (n + 1) → ℝ) → ℝ, G = fun y ↦ F fun i ↦
      y ⟨i, Finset.range_subset_range.mpr n.le_succ i.property⟩ := ⟨_, rfl⟩
    have hG : Measurable G := by
      rw [hGdef]
      exact hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    refine ⟨fun y ↦ if G y ∈ D then g (G y) (y ⟨n, Finset.self_mem_range_succ n⟩) else G y,
      Measurable.ite (hG hD) (hg.comp (hG.prodMk (measurable_pi_apply _))) hG, fun z ↦ ?_⟩
    rw [stoppedChain, hFz z, hGdef]

/-- If in `D` each step lowers the mean of `U` by `a`, up to an error `b`, then `n` steps lower it
by `n a` times the probability that the chain is still in `D`, up to an error `n b`. -/
theorem lintegral_stoppedChain_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hZ : iIndepFun Z P) (hν : ∀ n, HasLaw (Z n) ν P) (hg : Measurable (Function.uncurry g))
    (hD : MeasurableSet D) {U : ℝ → ℝ≥0∞} (hU : Measurable U) {a b : ℝ≥0∞}
    (hstep : ∀ r ∈ D, ∫⁻ z, U (g r z) ∂ν + a ≤ U r + b) (n : ℕ) :
    ∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) n) ∂P +
      n * a * P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} ≤ U r₀ + n * b := by
  classical
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ stoppedChain g D r₀ (Z · ω) n) P := fun n ↦ by
    obtain ⟨F, hF, hFz⟩ := exists_measurable_stoppedChain hg hD r₀ n
    simp only [hFz]
    exact hF.comp_aemeasurable (.of_eval fun i ↦ (hν i).aemeasurable)
  have hind : ∀ n, IndepFun (fun ω ↦ stoppedChain g D r₀ (Z · ω) n) (Z n) P := fun n ↦ by
    obtain ⟨F, hF, hFz⟩ := exists_measurable_stoppedChain hg hD r₀ n
    simp only [hFz]
    exact (hZ.indepFun_finset₀ (Finset.range n) {n} (by simp)
      fun i ↦ (hν i).aemeasurable).comp hF (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
  have hone : ∀ n, ∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) (n + 1)) ∂P +
      a * P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} ≤
        ∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) n) ∂P + b := fun n ↦ by
    obtain ⟨S, hS⟩ : ∃ S, S = fun ω ↦ stoppedChain g D r₀ (Z · ω) n := ⟨_, rfl⟩
    have hSm : AEMeasurable S P := hS ▸ hmeas n
    have hSi : IndepFun S (Z n) P := hS ▸ hind n
    have : IsProbabilityMeasure (P.map S) :=
      (Measure.isProbabilityMeasure_map_iff hSm).mpr inferInstance
    obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun p ↦ if p.1 ∈ D then g p.1 p.2 else p.1 := ⟨_, rfl⟩
    have hGm : Measurable G := by
      rw [hG]
      exact Measurable.ite (measurable_fst hD) hg measurable_fst
    have h₁ : ∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) (n + 1)) ∂P =
        ∫⁻ r, ∫⁻ z, U (G (r, z)) ∂ν ∂P.map S := by
      rw [← lintegral_prod (fun p ↦ U (G p)) (hU.comp hGm).aemeasurable, ← (hν n).map_eq,
        ← (indepFun_iff_map_prod_eq_prod_map_map hSm (hν n).aemeasurable).mp hSi,
        lintegral_map' (f := fun p ↦ U (G p)) (hU.comp hGm).aemeasurable
          (hSm.prodMk (hν n).aemeasurable)]
      simp only [hG, hS, stoppedChain]
    have h₂ : P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} = ∫⁻ r, D.indicator 1 r ∂P.map S := by
      rw [lintegral_indicator_one hD, Measure.map_apply_of_aemeasurable hSm hD, hS]
      rfl
    have h₃ : ∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) n) ∂P = ∫⁻ r, U r ∂P.map S := by
      rw [lintegral_map' hU.aemeasurable hSm, hS]
    have hin : Measurable fun r ↦ ∫⁻ z, U (G (r, z)) ∂ν := (hU.comp hGm).lintegral_prod_right'
    have hb : b = ∫⁻ _, b ∂P.map S := by simp
    rw [h₁, h₂, h₃, ← lintegral_const_mul _ (measurable_one.indicator hD),
      ← lintegral_add_left hin]
    conv_rhs => rw [hb, ← lintegral_add_left hU]
    refine lintegral_mono fun r ↦ ?_
    by_cases hr : r ∈ D
    · simpa [hG, hr] using hstep r hr
    · simp [hG, hr]
  induction n with
  | zero => simp [stoppedChain]
  | succ n ih =>
    have hanti : P {ω | stoppedChain g D r₀ (Z · ω) (n + 1) ∈ D} ≤
        P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} := measure_mono fun ω hω ↦ by
      by_contra hcon
      simp only [mem_ofPred_eq, stoppedChain] at hω hcon
      rw [ite_eq_right hcon] at hω
      exact hcon hω
    calc _ ≤ ∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) (n + 1)) ∂P + (n + 1 : ℕ) * a *
          P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} := add_le_add_right
            (mul_le_mul_right hanti _) _
      _ = (∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) (n + 1)) ∂P +
          a * P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D}) +
          n * a * P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} := by push_cast; ring
      _ ≤ (∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) n) ∂P + b) +
          n * a * P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D} := add_le_add_left (hone n) _
      _ = (∫⁻ ω, U (stoppedChain g D r₀ (Z · ω) n) ∂P +
          n * a * P {ω | stoppedChain g D r₀ (Z · ω) n ∈ D}) + b := by ring
      _ ≤ (U r₀ + n * b) + b := by gcongr
      _ = _ := by push_cast; ring

end chain

end TimeMonotoneODEs
