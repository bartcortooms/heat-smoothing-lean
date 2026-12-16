module

public import HeatSmoothing.MathlibStatement
public import HeatSmoothing.Bridge
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open MeasureTheory

namespace HeatCube

/-- §1. The uniform weights on the finite cube sum to one. -/
theorem uniformProbability (n : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

attribute [local instance] uniformProbability

/-- §5, Theorem 1, (2). Uniform integration is the normalized cube sum. -/
theorem uniformIntegral {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∫ x, g x ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))) =
      (∑ x, g x) / (2:ℝ)^n := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← div_eq_inv_mul, ← Finset.sum_div]
  rw [show (Fintype.card (Fin n → Bool) : ℝ) = 2^n by simp]

/-- §5, Theorem 1, (2). Identify the extended Lᵖ norm with the finite-sum p-th root.
This proof only integrates the real power of the norm, even for vector values. -/
theorem uniformNorm {n : ℕ} {p : ℝ} (hp : 0 < p) {E : Type*} [NormedAddCommGroup E]
    (g : (Fin n → Bool) → E) :
    eLpNorm g (ENNReal.ofReal p) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))) =
      ENNReal.ofReal (mean (fun x => ‖g x‖ ^ p) ^ (1 / p)) := by
  unfold mean
  rw [card_point, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top .of_discrete,
    ENNReal.toReal_ofReal hp.le, ← uniformIntegral (fun x => ‖g x‖ ^ p)]
  have hn : ∀ x, 0 ≤ ‖g x‖ ^ p := fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hn) (by positivity),
    ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (Filter.Eventually.of_forall hn)]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

end HeatCube
open HeatCube

/-- §5, Theorem 1, (2). The uniform probability version follows from the finite-sum estimate. -/
theorem mathlibHeatBound : MathlibHeatBound := by
  intro n d p t f hp hd ht μ χ fHat heatAt htail
  have hp0 : 0 < p := by linarith
  have hc : ∀ S, fHat S = (∑ x, f x * χ S x) / (2:ℝ)^n :=
    fun S => uniformIntegral (fun x => f x * χ S x)
  have h := standardHeatBound n d p t f hp hd ht (fun S hs => (hc S).symm.trans (htail S hs))
  unfold μ heatAt
  simp only [hc, uniformNorm hp0, Real.norm_eq_abs, mean, card_point]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal h
