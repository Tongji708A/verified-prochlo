import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedProchlo.LocalRandomizerAmplification

/-!
Prochlo / RAPPOR local randomized response, scaled by a denominator `D` over `ℤ`.

Each of `n` reports is a bit. A true one is kept with numerator `D - q` out of `D`
and flipped to zero with numerator `q`. A true zero is flipped to one with the
same numerator `q`. The expected number of observed ones, multiplied by `D`, is
`expectedScaledOnes`. Subtracting the noise floor `n * q` isolates the true count
whenever the flip rate is not one half (`D - 2 * q ≠ 0`).
-/

/-- Expected observed ones, scaled by denominator `D`, for flip numerator `q`. -/
def expectedScaledOnes (n trueOnes D q : ℤ) : ℤ :=
  trueOnes * (D - q) + (n - trueOnes) * q

/-- Debiasing removes the noise floor and leaves `trueOnes` times `D - 2 * q`. -/
theorem debiased_numerator_isolates_trueOnes (n trueOnes D q : ℤ) :
    expectedScaledOnes n trueOnes D q - n * q = trueOnes * (D - 2 * q) := by
  unfold expectedScaledOnes
  ring

/-- With no flips (`q = 0`, `D = 1`) the scaled expectation is the true count. -/
theorem unbiased_recovery_when_no_noise (n trueOnes : ℤ) :
    expectedScaledOnes n trueOnes 1 0 = trueOnes := by
  unfold expectedScaledOnes
  ring

/-- Away from a half flip rate, equal scaled expectations imply equal true counts. -/
theorem distinct_true_counts_identifiable_away_from_half
    (n t1 t2 D q : ℤ) (hSignal : D - 2 * q ≠ 0)
    (hEq : expectedScaledOnes n t1 D q = expectedScaledOnes n t2 D q) : t1 = t2 := by
  have h1 : expectedScaledOnes n t1 D q - n * q = t1 * (D - 2 * q) :=
    debiased_numerator_isolates_trueOnes n t1 D q
  have h2 : expectedScaledOnes n t2 D q - n * q = t2 * (D - 2 * q) :=
    debiased_numerator_isolates_trueOnes n t2 D q
  have hCancel : t1 * (D - 2 * q) = t2 * (D - 2 * q) := by
    rw [← h1, ← h2, hEq]
  exact mul_right_cancel₀ hSignal hCancel

/-- A half flip rate (`D = 2 * q`) erases every dependence on the true count. -/
theorem half_flip_rate_destroys_signal (n t1 q : ℤ) :
    expectedScaledOnes n t1 (2 * q) q = n * q := by
  unfold expectedScaledOnes
  ring

/-- Ten-percent flips on 1000 reports with 300 true ones: debiased numerator is `300 * 8`. -/
theorem concrete_10_percent_flip_check :
    expectedScaledOnes 1000 300 10 1 - 1000 * 1 = 300 * 8 := by
  decide

end VerifiedProchlo.LocalRandomizerAmplification
