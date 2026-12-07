# Verified Prochlo Encode-Shuffle-Analyze Crowd Privacy in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-prochlo/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-prochlo/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Prochlo: Strong Privacy for Analytics in the Crowd* by Andrea Bittau, {\'U}lfar Erlingsson, Petros Maniatis, Ilya Mironov, Ananth Raghunathan, David Lie, Mitch Rudominer, Ushasree Kode, Julien Tinnes, and Bernhard Seefeld (26th ACM Symposium on Operating Systems Principles — SOSP 2017, pp. 441–459 / [arXiv:1710.00901](https://arxiv.org/abs/1710.00901)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Prochlo** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Encode-Shuffle-Analyze Separation (`EncodeShuffleAnalyzeSplit.lean`)**: Proves that under nested encryption `outer(k_S, crowdId, inner(k_A, x))`, the Shuffler strips user metadata without learning `x` (`inner` pad bijection), while the Analyzer decrypts shuffled `x` without learning user index!
- **`k`-Anonymity Crowd Thresholding (`CrowdKThresholdDrop.lean`)**: Proves that every record delivered to the Analyzer belongs to a crowd partition of cardinality `≥ k`, guaranteeing at least `k - 1` indistinguishable peers per released item!
- **Unbiased Randomized-Response Estimator (`LocalRandomizerAmplification.lean`)**: Proves exact algebraic unbiasedness `(trueOnes * (1 - q) + (n - trueOnes) * q) - n * q = trueOnes * (1 - 2 * q)` over `ℤ`!
- **Singleton-Bucket Deanonymization Counterexample (`ProchloSoundnessExtractor.lean`)**: Exhibits how omitting Shuffler crowd-thresholding (`k = 1`) lets a rare `crowdId` of size `1` uniquely single out one user even after permutation, and proves `≥ 2` ambiguity for `k ≥ 2`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Nested two-layer encryption `Enc_Shuffler(crowdId, Enc_Analyzer(payload))` isolating client identity (`Shuffler`) from plaintext payload (`Analyzer`) | `esa_full_pipeline_recovers_crowd_and_msg`, `shuffler_view_hides_inner_message`, `network_eavesdropper_padS_hides_crowdId`, `shuffler_permutation_preserves_sum_of_messages`, `analyzer_receives_stripped_user_index` | [`EncodeShuffleAnalyzeSplit.lean`](VerifiedProchlo/EncodeShuffleAnalyzeSplit.lean) |
| Shuffler `k`-anonymity batch thresholding (`count(crowdId) ≥ k`) suppressing rare/unique crowd buckets before forwarding to Analyzer | `forwarded_bucket_has_at_least_k_items`, `rare_bucket_below_k_suppressed`, `at_least_k_minus_one_other_peers`, `stricter_threshold_subsumes_weaker`, `singleton_suppressed_for_k_ge_2` | [`CrowdKThresholdDrop.lean`](VerifiedProchlo/CrowdKThresholdDrop.lean) |
| Client-side local randomizer bit-flip + batch shuffling preserving unbiased aggregate frequency estimator `(obsOnes - n · q) / (1 - 2q)` | `debiased_numerator_isolates_trueOnes`, `unbiased_recovery_when_no_noise`, `distinct_true_counts_identifiable_away_from_half`, `half_flip_rate_destroys_signal`, `concrete_10_percent_flip_check` | [`LocalRandomizerAmplification.lean`](VerifiedProchlo/LocalRandomizerAmplification.lean) |
| Unique-bucket singling-out deanonymization when `k`-thresholding is omitted (`k = 1`) and Shuffler-Analyzer collusion linkability contrast | `omitting_k_threshold_allows_singleton_singling_out`, `unique_crowdId_inverts_any_permutation`, `shuffler_analyzer_collusion_recovers_both_uid_and_msg`, `k_threshold_blocks_unique_99_bucket` | [`ProchloSoundnessExtractor.lean`](VerifiedProchlo/ProchloSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **User Singling-Out Through Rare `crowdId` Metadata Despite Shuffling When `k = 1` ([`ProchloSoundnessExtractor.lean`](VerifiedProchlo/ProchloSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Permuting batch order does NOT hide rare quasi-identifiers inside the payload; if only `1` user in the batch emits `crowdId = rareApp`, the Analyzer trivially links that single decrypted report back to any external observation of `rareApp`!
   - **Our Solution**: We formalize this `count = 1` singleton linkability witness and prove that Prochlo's Shuffler enclave enforcing `count(crowdId) ≥ k` (`k ≥ 2`) guarantees every surviving bucket has `≥ k` distinct contributors.
2. **Estimator Division-by-Zero At Coin-Flip `q = 1/2` ([`LocalRandomizerAmplification.lean`](VerifiedProchlo/LocalRandomizerAmplification.lean))**:
   - **Open Problem During Verification**: At `1 - 2q = 0` (`50%` flip rate), `(1 - q) = q` annihilates `trueOnes` completely (`0 * trueOnes = 0`)!
   - **Our Solution**: We prove injectivity of expected count in `trueOnes` specifically under `1 - 2 * q ≠ 0`!

## Scope

This repository mechanizes nested Shuffler-Analyzer separation, `k`-anonymity crowd thresholding, randomized-response estimator unbiasedness, and singleton-bucket / `2q = 1` defenses of Prochlo.

## Axiom Audit

[`VerifiedProchlo/Audit/Axioms.lean`](VerifiedProchlo/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedProchlo/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_prochlo,
  author       = {Xu, Hao},
  title        = {{Verified Prochlo}: A {Lean~4} Formalization of Encode-Shuffle-Analyze (ESA) Three-Stage Isolation, $k$-Anonymity Crowd Thresholding, Split Nested Encryption, and Small-Batch Singling-Out Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-prochlo}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Prochlo: Strong Privacy for Analytics in the Crowd* by Andrea Bittau, {\'U}lfar Erlingsson, Petros Maniatis, Ilya Mironov, Ananth Raghunathan, David Lie, Mitch Rudominer, Ushasree Kode, Julien Tinnes, and Bernhard Seefeld (26th ACM Symposium on Operating Systems Principles — SOSP 2017, pp. 441–459 / [arXiv:1710.00901](https://arxiv.org/abs/1710.00901)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
