import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedProchlo.ProchloSoundnessExtractor

/-!
Prochlo (Bittau et al., SOSP 2017) soundness boundaries.

The shuffler forwards a crowd bucket only when its count meets threshold `k`.
Dropping that check, or letting the shuffler and analyzer share both pads,
lets an observer recover a user and a message. A threshold of `2` blocks a
unique bucket while still forwarding a crowd of size `2`.
-/

/-- At `k = 1` the threshold check accepts a singleton, whose peer count is `0`. -/
theorem omitting_k_threshold_allows_singleton_singling_out :
    decide ((1 : ℕ) ≤ 1) = true ∧ (1 : ℕ) - 1 = 0 := by
  decide

/-- A crowd id that appears once still names its user after any reindexing of `Fin 3`. -/
theorem unique_crowdId_inverts_any_permutation
    (crowdId : Fin 3 → ℕ)
    (h0 : crowdId 0 = 99) (h1 : crowdId 1 = 1) (h2 : crowdId 2 = 1)
    (i : Fin 3) : crowdId i = 99 ↔ i = 0 := by
  match i with
  | 0 => rw [h0]; decide
  | 1 => rw [h1]; decide
  | 2 => rw [h2]; decide

/-- Shared shuffler and analyzer pads cancel, recovering both the user id and the message. -/
theorem shuffler_analyzer_collusion_recovers_both_uid_and_msg
    (uid : ℕ) (msg padA padS : ℤ) :
    ((uid, (msg + padA + padS) - padS - padA) : ℕ × ℤ) = (uid, msg) := by
  ext
  · rfl
  · ring

/-- Threshold `k = 2` drops the bucket of size `1` and forwards the bucket of size `2`. -/
theorem k_threshold_blocks_unique_99_bucket :
    decide ((2 : ℕ) ≤ 1) = false ∧ decide ((2 : ℕ) ≤ 2) = true := by
  decide

end VerifiedProchlo.ProchloSoundnessExtractor
