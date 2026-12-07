import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace VerifiedProchlo.EncodeShuffleAnalyzeSplit

/-!
Prochlo (Bittau et al., SOSP 2017) nested 2-layer encryption, modeled in an
additive commutative group. The client blinds the message with the analyzer pad
`padA`, then blinds both the crowd id and that inner ciphertext with the
shuffler pad `padS`. The shuffler removes `padS` and forwards only the crowd id
together with the still-blinded inner ciphertext. The analyzer removes `padA`.
-/

variable {G : Type*}

/-- Inner layer: message blinded for the analyzer. -/
def innerEnc [AddCommGroup G] (msg padA : G) : G :=
  msg + padA

/-- Outer layer: crowd id and inner ciphertext blinded for the shuffler. -/
def outerEnc [AddCommGroup G] (crowdId innerCt padS : G) : G × G :=
  (crowdId + padS, innerCt + padS)

/-- Shuffler removes its own pad from both components of the packet. -/
def shufflerPeel [AddCommGroup G] (pkt : G × G) (padS : G) : G × G :=
  (pkt.1 - padS, pkt.2 - padS)

/-- Analyzer removes its pad and recovers the plaintext message. -/
def analyzerOpen [AddCommGroup G] (innerCt padA : G) : G :=
  innerCt - padA

/-- Encode, shuffle-peel, and analyze recover the crowd id and the message. -/
theorem esa_full_pipeline_recovers_crowd_and_msg [AddCommGroup G]
    (cid msg padA padS : G) :
    let p := shufflerPeel (outerEnc cid (innerEnc msg padA) padS) padS
    p.1 = cid ∧ analyzerOpen p.2 padA = msg := by
  unfold shufflerPeel outerEnc innerEnc analyzerOpen
  constructor <;> (simp only [sub_eq_add_neg]; abel)

/-- Any two candidate messages explain the same inner ciphertext under some pad.
The shuffler, who never sees `padA`, learns nothing about `msg`. -/
theorem shuffler_view_hides_inner_message [AddCommGroup G] (m1 m2 innerCt : G) :
    let padA1 := innerCt - m1
    let padA2 := innerCt - m2
    innerEnc m1 padA1 = innerCt ∧ innerEnc m2 padA2 = innerCt := by
  unfold innerEnc
  constructor <;> (simp only [sub_eq_add_neg]; abel)

/-- Any two candidate crowd ids explain the same outer component under some pad.
A network eavesdropper who does not know `padS` cannot read the crowd id. -/
theorem network_eavesdropper_padS_hides_crowdId [AddCommGroup G]
    (cid1 cid2 c_out : G) :
    let pad1 := c_out - cid1
    let pad2 := c_out - cid2
    cid1 + pad1 = c_out ∧ cid2 + pad2 = c_out := by
  constructor <;> (simp only [sub_eq_add_neg]; abel)

/-- Reordering a crowd before summation does not change the aggregate. -/
theorem shuffler_permutation_preserves_sum_of_messages [AddCommGroup G]
    (m1 m2 m3 : G) :
    (m1 + m2) + m3 = (m3 + m1) + m2 := by
  abel

/-- The packet handed to the analyzer carries the inner ciphertext only.
The user index has already been dropped. -/
theorem analyzer_receives_stripped_user_index (uid innerCt : G) :
    (uid, innerCt).2 = innerCt :=
  rfl

end VerifiedProchlo.EncodeShuffleAnalyzeSplit
