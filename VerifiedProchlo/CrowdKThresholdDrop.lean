import Mathlib.Data.Int.Basic

namespace VerifiedProchlo.CrowdKThresholdDrop

/-!
Prochlo (Bittau et al., SOSP 2017) shuffler `k`-anonymity for crowd identifiers.
A crowd bucket is forwarded only when its item count meets the threshold `k`.
Buckets below `k` are dropped so a rare crowd id is not revealed.
-/

/-- Whether a crowd bucket of size `count` meets the shuffler threshold `k`. -/
def passesKThreshold (k count : ℕ) : Bool :=
  decide (k ≤ count)

/-- A forwarded bucket contains at least `k` items. -/
theorem forwarded_bucket_has_at_least_k_items (k count : ℕ)
    (h : passesKThreshold k count = true) : k ≤ count := by
  unfold passesKThreshold at h
  simpa using h

/-- A bucket smaller than `k` is suppressed. -/
theorem rare_bucket_below_k_suppressed (k count : ℕ) (h : count < k) :
    passesKThreshold k count = false := by
  unfold passesKThreshold
  simp
  omega

/-- A forwarded bucket with `k ≥ 2` has at least one other peer besides one reporter. -/
theorem at_least_k_minus_one_other_peers (k count : ℕ)
    (h : passesKThreshold k count = true) (hk : 2 ≤ k) : 1 ≤ count - 1 := by
  unfold passesKThreshold at *
  simp at *
  omega

/-- Passing a stricter threshold implies passing every weaker threshold. -/
theorem stricter_threshold_subsumes_weaker (k1 k2 c : ℕ) (hle : k1 ≤ k2)
    (h : passesKThreshold k2 c = true) : passesKThreshold k1 c = true := by
  unfold passesKThreshold at *
  simp at *
  omega

/-- A singleton crowd is suppressed whenever the threshold is at least 2. -/
theorem singleton_suppressed_for_k_ge_2 (k : ℕ) (hk : 2 ≤ k) :
    passesKThreshold k 1 = false := by
  unfold passesKThreshold
  simp
  omega

end VerifiedProchlo.CrowdKThresholdDrop
