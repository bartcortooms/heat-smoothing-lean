module

public import HeatSmoothing.MathlibBridge
public import HeatSmoothing.Hilbert

public section

open MeasureTheory HeatCube
namespace HeatSmoothing

/-- §1. The real coefficient computed with the uniform integral is the
finite average used throughout the proof. -/
private theorem fourier {n : ℕ} (f : Point n → ℝ) (S : Finset (Fin n)) :
    (∫ x, f x * walsh S x ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))) =
      coeff f S := by
  rw [uniformIntegral, coeff, mean, card_point]

/-- §1. The decay coefficient in Theorem 1 is nonnegative. -/
private theorem decay_nonneg {p : ℝ} (hp : 2 ≤ p) (d : ℕ) : 0 ≤ decay p d := by
  have : 0 < p - 1 := by linarith
  unfold decay
  positivity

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
  exact mathlibHeatBound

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
  intro n d p f hp hd μ χ fHat D c htail
  have hp0 : 0 < p := by linarith
  have hc : fHat = coeff f := funext (fourier f)
  have ht : tail d f := by rwa [hc] at htail
  have hD : D = generator f := by unfold D; rw [hc]; rfl
  rw [hD, uniformNorm hp0, uniformNorm hp0, ← ENNReal.ofReal_mul (show 0 ≤ c from decay_nonneg hp d)]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (generatorBound n d p f hd hp ht)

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
  intro n d p f hp hd μ χ fHat D c htail
  have hc : fHat = coeff f := funext (fourier f)
  have ht : tail d f := by rwa [hc] at htail
  have hD : D = generator f := by unfold D; rw [hc]; rfl
  rw [hD, uniformIntegral, uniformIntegral]
  have bound := pairingBound n d p f hd hp ht
  unfold moment mean at bound
  rw [card_point] at bound
  exact bound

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
  intro H _ _ n d p t f hp hd ht μ χ fHat heatAt htail
  have hp0 : 0 < p := by linarith
  have pos (g : Point n → H) : 0 ≤ vMoment p g :=
    mean_nonneg (fun _ => by positivity)
  have h := Real.rpow_le_rpow (pos (vHeat t f))
    (hilbertHeatBound H n d p t f hd hp ht htail) (by positivity : 0 ≤ 1 / p)
  have hRate : -(4 * (p - 1) / p) * rate d * t * (1 / p) =
      -((p - 1) / (256 * p^2)) * d * t / (1 + (Nat.log 2 d : ℝ))^2 := by
    unfold rate
    rw [add_comm (1 : ℝ) (Nat.log 2 d : ℝ)]
    field_simp
    ring
  rw [Real.mul_rpow (Real.exp_pos _).le (pos f), ← Real.exp_mul, hRate] at h
  rw [uniformNorm hp0, uniformNorm hp0, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal h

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
  intro H _ _ n d p f hp hd μ χ fHat D c htail
  have hp0 : 0 < p := by linarith
  have h := hilbertGeneratorBound H n d p f hd hp htail
  rw [← decay_eq] at h
  rw [uniformNorm hp0, uniformNorm hp0, ← ENNReal.ofReal_mul (show 0 ≤ c from decay_nonneg hp d)]
  exact ENNReal.ofReal_le_ofReal h

end HeatSmoothing
