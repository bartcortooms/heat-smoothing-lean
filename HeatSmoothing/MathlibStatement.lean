module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log

@[expose] public section

open MeasureTheory

/-- §1, Theorem 1, (2). Uniform probability on the Boolean cube, real functions, finite real p. -/
def MathlibHeatBound : Prop :=
  ∀ (n d : ℕ) (p t : ℝ) (f : (Fin n → Bool) → ℝ), 2 ≤ p → 1 ≤ d → 0 ≤ t →
    let μ := (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) := ∫ x, f x * χ S x ∂μ
    let heatAt (x : Fin n → Bool) :=
      ∑ S : Finset (Fin n), Real.exp (-t * S.card) * fHat S * χ S x
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      eLpNorm heatAt (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Real.exp (-((p-1)/(256*p^2)) * d * t / (1 + (Nat.log 2 d : ℝ))^2)) *
          eLpNorm f (ENNReal.ofReal p) μ
