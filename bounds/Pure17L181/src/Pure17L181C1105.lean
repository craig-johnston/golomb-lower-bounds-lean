import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90522 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90523 : Forces 17 181 15 [1,3,14,12,0,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step114015 : Forces 17 181 16 [1,3,0,12,14,0,9,0,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step114016 : Forces 17 181 16 [1,3,15,12,14,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144587 : Forces 17 181 17 [1,3,0,12,14,15,9,0,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step144588 : Forces 17 181 17 [1,3,16,12,14,15,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c590628cb2620e2d061482894104206),(46,p 0x2185062c831465931071483094144208),(2,p 0x2185062c7b146592d071483094144208),(78,p 0x10c28316358a32b96838a418420a),(321,p 0x10c28316318a32b948389418420a),(379,p 0x85f318b18c51754941c420c),(81,p 0x85b318b18c51754941c420c),(308,p 0x2164c62cbaa420e),(14,p 0x6cc6309a2420e),(29,p 0x1b318c264210),(754,p 0x318c264210),(224,p 0xc6304210)] ?_
  decide +kernel

theorem step167269 : Forces 17 181 18 [1,3,0,12,14,15,9,16,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167270 : Forces 17 181 18 [1,3,17,12,14,15,9,16,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step177505 : Forces 17 181 20 [1,3,0,12,14,15,9,16,17,10,8,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177506 : Forces 17 181 20 [1,3,19,12,14,15,9,16,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step177507 : Forces 17 181 20 [1,3,0,12,14,15,9,16,17,10,8,19,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177508 : Forces 17 181 20 [1,3,0,12,14,15,9,16,17,10,8,0,19,6,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step175815 : Forces 17 181 19 [1,3,0,12,14,15,9,16,17,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177507⟩, step177508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167271 : Forces 17 181 18 [1,3,0,12,14,15,9,16,17,10,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step175815
  decide +kernel

theorem step167272 : Forces 17 181 18 [1,3,0,12,14,15,9,16,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167273 : Forces 17 181 18 [1,3,0,12,14,15,9,16,0,10,8,0,17,6,5,2] [] Required := by
  refine priced 10007 [(455,p 0x10a0c590628c98940b49c524c34618830c2),(1136,p 0x19318b2a4a5024318818c2)] ?_
  decide +kernel

theorem step144589 : Forces 17 181 17 [1,3,0,12,14,15,9,16,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167271⟩, True.intro⟩, True.intro⟩, step167272⟩, step167273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144590 : Forces 17 181 17 [1,3,0,12,14,15,9,0,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step144591 : Forces 17 181 17 [1,3,0,12,14,15,9,0,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144592 : Forces 17 181 17 [1,3,0,12,14,15,9,0,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114017 : Forces 17 181 16 [1,3,0,12,14,15,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144589⟩, step144590⟩, True.intro⟩, True.intro⟩, step144591⟩, step144592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144593 : Forces 17 181 17 [1,3,0,12,14,0,9,15,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144594 : Forces 17 181 17 [1,3,16,12,14,0,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167274 : Forces 17 181 18 [1,3,0,12,14,16,9,15,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167275 : Forces 17 181 18 [1,3,17,12,14,16,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167276 : Forces 17 181 18 [1,3,0,12,14,16,9,15,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167277 : Forces 17 181 18 [1,3,0,12,14,16,9,15,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167278 : Forces 17 181 18 [1,3,0,12,14,16,9,15,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144595 : Forces 17 181 17 [1,3,0,12,14,16,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167276⟩, True.intro⟩, True.intro⟩, step167277⟩, step167278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144596 : Forces 17 181 17 [1,3,0,12,14,0,9,15,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step144597 : Forces 17 181 17 [1,3,0,12,14,0,9,15,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144598 : Forces 17 181 17 [1,3,0,12,14,0,9,15,0,10,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(303,p 0x85062c731464b4a05a4e4c8314418834618830c2),(606,p 0x84e62c63145cb4a0524e44731439882c518828c2),(152,p 0xc98c59525281e318a24418820c2),(1363,p 0x94a4318c)] ?_
  decide +kernel

theorem step114018 : Forces 17 181 16 [1,3,0,12,14,0,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144594⟩, True.intro⟩, True.intro⟩, step144595⟩, True.intro⟩, True.intro⟩, step144596⟩, True.intro⟩, True.intro⟩, step144597⟩, step144598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144599 : Forces 17 181 17 [1,3,0,12,14,0,9,0,15,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144600 : Forces 17 181 17 [1,3,16,12,14,0,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071e318a),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step144601 : Forces 17 181 17 [1,3,0,12,14,16,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step144602 : Forces 17 181 17 [1,3,0,12,14,0,9,16,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step144603 : Forces 17 181 17 [1,3,0,12,14,0,9,0,15,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b0835635aa2e5a0e4c8314398834518828c2),(435,p 0x42835839ab2e520e44731439882c518828c2),(1739,p 0x10840631818c6)] ?_
  decide +kernel

theorem step144604 : Forces 17 181 17 [1,3,0,12,14,0,9,0,15,10,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x85062c631431892e5a0e4c831439882c518828c2),(666,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step114019 : Forces 17 181 16 [1,3,0,12,14,0,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144600⟩, True.intro⟩, True.intro⟩, step144601⟩, True.intro⟩, step144602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144603⟩, step144604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114020 : Forces 17 181 16 [1,3,0,12,14,0,9,0,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac20d58d6a8cae5a0e4c8314398834618830c2),(435,p 0x10a0d60e6accae520e44831439882c518828c2),(869,p 0x990840631818c6),(435,p 0x4c8420318c)] ?_
  decide +kernel

theorem step114021 : Forces 17 181 16 [1,3,0,12,14,0,9,0,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90524 : Forces 17 181 15 [1,3,0,12,14,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114016⟩, True.intro⟩, True.intro⟩, step114017⟩, True.intro⟩, step114018⟩, step114019⟩, True.intro⟩, True.intro⟩, step114020⟩, step114021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114022 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114023 : Forces 17 181 16 [1,3,15,12,0,14,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144605 : Forces 17 181 17 [1,3,0,12,15,14,9,0,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step144606 : Forces 17 181 17 [1,3,16,12,15,14,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c264210)] ?_
  decide +kernel

theorem step144607 : Forces 17 181 17 [1,3,0,12,15,14,9,16,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step144608 : Forces 17 181 17 [1,3,0,12,15,14,9,0,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(429,p 0x10c28316418a1ac4992d0716830941442083c718838c2),(428,p 0x216cc62c631454941c420c24418820c2),(143,p 0x10b26316318a26420e24418820c2),(143,p 0x18c60842018c6)] ?_
  decide +kernel

theorem step144609 : Forces 17 181 17 [1,3,0,12,15,14,9,0,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step144610 : Forces 17 181 17 [1,3,0,12,15,14,9,0,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114024 : Forces 17 181 16 [1,3,0,12,15,14,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144607⟩, step144608⟩, True.intro⟩, True.intro⟩, step144609⟩, step144610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144611 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144612 : Forces 17 181 17 [1,3,16,12,0,14,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step167279 : Forces 17 181 18 [1,3,0,12,16,14,9,15,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167280 : Forces 17 181 18 [1,3,17,12,16,14,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167281 : Forces 17 181 18 [1,3,0,12,16,14,9,15,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167282 : Forces 17 181 18 [1,3,0,12,16,14,9,15,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step167283 : Forces 17 181 18 [1,3,0,12,16,14,9,15,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144613 : Forces 17 181 17 [1,3,0,12,16,14,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167281⟩, True.intro⟩, True.intro⟩, step167282⟩, step167283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144614 : Forces 17 181 17 [1,3,0,12,0,14,9,15,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(371,p 0x10b66316318a1e314824418820c2),(370,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step144615 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144616 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,10,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114025 : Forces 17 181 16 [1,3,0,12,0,14,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144612⟩, True.intro⟩, step144613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144614⟩, True.intro⟩, True.intro⟩, step144615⟩, step144616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144617 : Forces 17 181 17 [1,3,0,12,0,14,9,0,15,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144618 : Forces 17 181 17 [1,3,16,12,0,14,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071a2948)] ?_
  decide +kernel

theorem step167284 : Forces 17 181 18 [1,3,0,12,16,14,9,0,15,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167285 : Forces 17 181 18 [1,3,17,12,16,14,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step167286 : Forces 17 181 18 [1,3,0,12,16,14,9,17,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167287 : Forces 17 181 18 [1,3,0,12,16,14,9,0,15,10,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167288 : Forces 17 181 18 [1,3,0,12,16,14,9,0,15,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144619 : Forces 17 181 17 [1,3,0,12,16,14,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167287⟩, step167288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144620 : Forces 17 181 17 [1,3,0,12,0,14,9,16,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step144621 : Forces 17 181 17 [1,3,0,12,0,14,9,0,15,10,8,16,0,6,5,2] [] Required := by
  refine priced 101 [(4,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(2,p 0x8506b0835635aa2e5a0e250622394834518828c2),(4,p 0x6b5a44841c294a1c318818c2),(3,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step144622 : Forces 17 181 17 [1,3,0,12,0,14,9,0,15,10,8,0,16,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x85062c6b1431892e520e25062239482c518828c2),(1177,p 0xc98c59321071a294824318818c2)] ?_
  decide +kernel

theorem step114026 : Forces 17 181 16 [1,3,0,12,0,14,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144618⟩, True.intro⟩, step144619⟩, True.intro⟩, True.intro⟩, step144620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144621⟩, step144622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114027 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,10,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114028 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,10,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(469,p 0x10a0c58e628cae5a0e25062239482c518828c2),(625,p 0x3263165d321071a294824318818c2),(1094,p 0x32631655121071a29481c318818c2),(156,p 0x4c8420294a)] ?_
  decide +kernel

theorem step90525 : Forces 17 181 15 [1,3,0,12,0,14,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114023⟩, True.intro⟩, step114024⟩, True.intro⟩, True.intro⟩, step114025⟩, step114026⟩, True.intro⟩, True.intro⟩, step114027⟩, step114028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114029 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114030 : Forces 17 181 16 [1,3,15,12,0,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144623 : Forces 17 181 17 [1,3,0,12,15,0,9,14,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144624 : Forces 17 181 17 [1,3,16,12,15,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167289 : Forces 17 181 18 [1,3,0,12,15,16,9,14,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167290 : Forces 17 181 18 [1,3,17,12,15,16,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167291 : Forces 17 181 18 [1,3,0,12,15,16,9,14,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step167292 : Forces 17 181 18 [1,3,0,12,15,16,9,14,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167293 : Forces 17 181 18 [1,3,0,12,15,16,9,14,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144625 : Forces 17 181 17 [1,3,0,12,15,16,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167291⟩, True.intro⟩, True.intro⟩, step167292⟩, step167293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167294 : Forces 17 181 18 [1,3,0,12,15,0,9,14,16,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step167295 : Forces 17 181 18 [1,3,17,12,15,0,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 48 ?_
  decide +kernel

theorem step167296 : Forces 17 181 18 [1,3,0,12,15,17,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step167297 : Forces 17 181 18 [1,3,0,12,15,0,9,14,16,10,8,17,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step167298 : Forces 17 181 18 [1,3,0,12,15,0,9,14,16,10,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144626 : Forces 17 181 17 [1,3,0,12,15,0,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167295⟩, True.intro⟩, True.intro⟩, step167296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167297⟩, step167298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144627 : Forces 17 181 17 [1,3,0,12,15,0,9,14,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144628 : Forces 17 181 17 [1,3,0,12,15,0,9,14,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114031 : Forces 17 181 16 [1,3,0,12,15,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144624⟩, True.intro⟩, True.intro⟩, step144625⟩, True.intro⟩, True.intro⟩, step144626⟩, True.intro⟩, True.intro⟩, step144627⟩, step144628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144629 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144630 : Forces 17 181 17 [1,3,16,12,0,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step167299 : Forces 17 181 18 [1,3,0,12,16,15,9,14,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167300 : Forces 17 181 18 [1,3,17,12,16,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167301 : Forces 17 181 18 [1,3,0,12,16,15,9,14,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step167302 : Forces 17 181 18 [1,3,0,12,16,15,9,14,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step167303 : Forces 17 181 18 [1,3,0,12,16,15,9,14,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144631 : Forces 17 181 17 [1,3,0,12,16,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167301⟩, True.intro⟩, True.intro⟩, step167302⟩, step167303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144632 : Forces 17 181 17 [1,3,0,12,0,15,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x430a0c58e628631231882239482c518828c2),(641,p 0x10b66316318a1e294824418820c2),(513,p 0xc630294a)] ?_
  decide +kernel

theorem step144633 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144634 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,10,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114032 : Forces 17 181 16 [1,3,0,12,0,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144630⟩, True.intro⟩, step144631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144632⟩, True.intro⟩, True.intro⟩, step144633⟩, step144634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114033 : Forces 17 181 16 [1,3,0,12,0,0,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x10c28316398a18c48c620aa239482c518828c2),(641,p 0x42d98c58c62889e294824418820c2),(513,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114034 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,10,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114035 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,10,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1250,p 0x3263165494a079a29481c318818c2),(833,p 0x3263164c94a079629481c318818c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step90526 : Forces 17 181 15 [1,3,0,12,0,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114030⟩, True.intro⟩, step114031⟩, step114032⟩, True.intro⟩, True.intro⟩, step114033⟩, True.intro⟩, True.intro⟩, step114034⟩, step114035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114036 : Forces 17 181 16 [1,3,0,12,0,0,9,0,14,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step114037 : Forces 17 181 16 [1,3,15,12,0,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144635 : Forces 17 181 17 [1,3,0,12,15,0,9,0,14,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144636 : Forces 17 181 17 [1,3,16,12,15,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step167304 : Forces 17 181 18 [1,3,0,12,15,16,9,0,14,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167305 : Forces 17 181 18 [1,3,17,12,15,16,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step167306 : Forces 17 181 18 [1,3,0,12,15,16,9,17,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step167307 : Forces 17 181 18 [1,3,0,12,15,16,9,0,14,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167308 : Forces 17 181 18 [1,3,0,12,15,16,9,0,14,10,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step144637 : Forces 17 181 17 [1,3,0,12,15,16,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167307⟩, step167308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167309 : Forces 17 181 18 [1,3,0,12,15,0,9,16,14,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step167310 : Forces 17 181 18 [1,3,17,12,15,0,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step167311 : Forces 17 181 18 [1,3,0,12,15,17,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 32 ?_
  decide +kernel

theorem step167312 : Forces 17 181 18 [1,3,0,12,15,0,9,16,14,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167313 : Forces 17 181 18 [1,3,0,12,15,0,9,16,14,10,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144638 : Forces 17 181 17 [1,3,0,12,15,0,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167310⟩, True.intro⟩, True.intro⟩, step167311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167312⟩, step167313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144639 : Forces 17 181 17 [1,3,0,12,15,0,9,0,14,10,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144640 : Forces 17 181 17 [1,3,0,12,15,0,9,0,14,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114038 : Forces 17 181 16 [1,3,0,12,15,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144636⟩, True.intro⟩, True.intro⟩, step144637⟩, True.intro⟩, step144638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144639⟩, step144640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114039 : Forces 17 181 16 [1,3,0,12,0,15,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114040 : Forces 17 181 16 [1,3,0,12,0,0,9,15,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114041 : Forces 17 181 16 [1,3,0,12,0,0,9,0,14,10,8,15,0,6,5,2] [] Required := by
  refine priced 10001 [(682,p 0x10a0d6106ac6b545cb41c9a2394834518828c2),(227,p 0x426b584c841c79a294824418820c2),(1818,p 0x421034529418c6)] ?_
  decide +kernel

theorem step114042 : Forces 17 181 16 [1,3,0,12,0,0,9,0,14,10,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c58d62863125ca41c99e39482c518828c2),(953,p 0x6cc62c631454941c89e294824418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step90527 : Forces 17 181 15 [1,3,0,12,0,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114037⟩, True.intro⟩, step114038⟩, step114039⟩, True.intro⟩, step114040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114041⟩, step114042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90528 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51964b41caa2394834618830c2),(1,p 0x1ad69321081a294a1c318818c2),(6,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step90529 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x21418b1cc5195cb41c9a239482c518828c2),(476,p 0x1d318b18c51754941c89e314824418820c2),(953,p 0x18c61544841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71694 : Forces 17 181 14 [1,3,0,12,0,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90523⟩, True.intro⟩, step90524⟩, step90525⟩, True.intro⟩, step90526⟩, step90527⟩, True.intro⟩, True.intro⟩, step90528⟩, step90529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53641 : Forces 17 181 13 [1,3,0,12,0,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71694
  decide +kernel

end Pure17L181
