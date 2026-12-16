module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log

public section

/-!
# Almost linear heat smoothing on the Hamming cube for exponents at least two

Theorem 1 of the accompanying paper. Each bit encodes a uniform sign, true
representing −1. The d-tail condition is the vanishing of every coefficient
of order less than d, including the mean. The positive generator D has
eigenvalue |S| at S. The vector coefficients are finite uniform sums,
so completeness of the real inner product space is unnecessary.
-/

open MeasureTheory
namespace HeatSmoothing

/-- Theorem 1 (2). Scalar heat decay with prefactor one at every nonnegative time. -/
theorem MathlibHeatBound :
  ∀ (n d : ℕ) (p t : ℝ) (f : (Fin n → Bool) → ℝ), 2 ≤ p → 1 ≤ d → 0 ≤ t →
    let μ := (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) := ∫ x, f x * χ S x ∂μ
    let heatAt (x : Fin n → Bool) :=
      ∑ S : Finset (Fin n), Real.exp (-t * S.card) * fHat S * χ S x
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      eLpNorm heatAt (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Real.exp (-((p-1)/(256*p^2)) * d * t / (1 + (Nat.log 2 d : ℝ))^2)) *
          eLpNorm f (ENNReal.ofReal p) μ := by
  sorry

/-- Theorem 1 (2). The Lᵖ norm of the positive generator dominates c times the input norm. -/
theorem GeneratorBound :
  ∀ (n d : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ), 2 ≤ p → 1 ≤ d →
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) := ∫ x, f x * χ S x ∂μ
    let D (x : Fin n → Bool) := ∑ S : Finset (Fin n), (S.card : ℝ) * fHat S * χ S x
    let c := (p - 1) * d / (256 * p^2 * ((Nat.log 2 d : ℝ) + 1)^2)
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm D (ENNReal.ofReal p) μ := by
  sorry

/-- Theorem 1 (1). Real scalar pairing with the norming power, zero at a zero of f. -/
theorem PairingBound :
  ∀ (n d : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ), 2 ≤ p → 1 ≤ d →
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) := ∫ x, f x * χ S x ∂μ
    let D (x : Fin n → Bool) := ∑ S : Finset (Fin n), (S.card : ℝ) * fHat S * χ S x
    let c := (p - 1) * d / (256 * p^2 * ((Nat.log 2 d : ℝ) + 1)^2)
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      c * (∫ x, |f x| ^ p ∂μ) ≤ ∫ x, |f x| ^ (p - 2) * f x * D x ∂μ := by
  sorry

/-- Theorem 1 (2). Heat decay for functions into a real inner product space. -/
theorem HilbertHeatBound :
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n d : ℕ) (p t : ℝ) (f : (Fin n → Bool) → H), 2 ≤ p → 1 ≤ d → 0 ≤ t →
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) :=
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ • ∑ x, χ S x • f x
    let heatAt (x : Fin n → Bool) :=
      ∑ S : Finset (Fin n), (Real.exp (-t * S.card) * χ S x) • fHat S
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      eLpNorm heatAt (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Real.exp (-((p-1)/(256*p^2)) * d * t / (1 + (Nat.log 2 d : ℝ))^2)) *
          eLpNorm f (ENNReal.ofReal p) μ := by
  sorry

/-- Theorem 1 (2). Generator lower bound in the same vector norm. -/
theorem HilbertGeneratorBound :
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n d : ℕ) (p : ℝ) (f : (Fin n → Bool) → H), 2 ≤ p → 1 ≤ d →
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) :=
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ • ∑ x, χ S x • f x
    let D (x : Fin n → Bool) :=
      ∑ S : Finset (Fin n), ((S.card : ℝ) * χ S x) • fHat S
    let c := (p - 1) * d / (256 * p^2 * ((Nat.log 2 d : ℝ) + 1)^2)
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm D (ENNReal.ofReal p) μ := by
  sorry

end HeatSmoothing
