import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90754 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,9,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90755 : Forces 17 181 15 [1,3,14,12,0,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step114491 : Forces 17 181 16 [1,3,0,12,14,0,10,0,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step114492 : Forces 17 181 16 [1,3,15,12,14,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step145259 : Forces 17 181 17 [1,3,0,12,14,15,10,0,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step145260 : Forces 17 181 17 [1,3,16,12,14,15,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c590628cb2620e2d061482894104206),(46,p 0x2185062c831465931071483094144208),(2,p 0x2185062c7b146592d071483094144208),(78,p 0x10c28316358a32b96838a418420a),(321,p 0x10c28316318a32b948389418420a),(379,p 0x85f318b18c51754941c420c),(81,p 0x85b318b18c51754941c420c),(308,p 0x2164c62cbaa420e),(14,p 0x6cc6309a2420e),(29,p 0x1b318c264210),(754,p 0x318c264210),(224,p 0xc6304210)] ?_
  decide +kernel

theorem step145261 : Forces 17 181 17 [1,3,0,12,14,15,10,16,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step145262 : Forces 17 181 17 [1,3,0,12,14,15,10,0,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145263 : Forces 17 181 17 [1,3,0,12,14,15,10,0,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step145264 : Forces 17 181 17 [1,3,0,12,14,15,10,0,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114493 : Forces 17 181 16 [1,3,0,12,14,15,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145261⟩, step145262⟩, True.intro⟩, True.intro⟩, step145263⟩, step145264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145265 : Forces 17 181 17 [1,3,0,12,14,0,10,15,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145266 : Forces 17 181 17 [1,3,16,12,14,0,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step145267 : Forces 17 181 17 [1,3,0,12,14,16,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step145268 : Forces 17 181 17 [1,3,0,12,14,0,10,15,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145269 : Forces 17 181 17 [1,3,0,12,14,0,10,15,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step145270 : Forces 17 181 17 [1,3,0,12,14,0,10,15,0,9,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x85062c731464b4a05a4e4c8314418834618830c2),(294,p 0x85062c6b1464b4a05a4e4c8314398834518828c2),(98,p 0x84e62c63145cb4a0524e44831431882c518828c2),(1275,p 0xc98c59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step114494 : Forces 17 181 16 [1,3,0,12,14,0,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145266⟩, True.intro⟩, True.intro⟩, step145267⟩, True.intro⟩, True.intro⟩, step145268⟩, True.intro⟩, True.intro⟩, step145269⟩, step145270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145271 : Forces 17 181 17 [1,3,0,12,14,0,10,0,15,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145272 : Forces 17 181 17 [1,3,16,12,14,0,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step145273 : Forces 17 181 17 [1,3,0,12,14,16,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step145274 : Forces 17 181 17 [1,3,0,12,14,0,10,16,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step145275 : Forces 17 181 17 [1,3,0,12,14,0,10,0,15,9,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145276 : Forces 17 181 17 [1,3,0,12,14,0,10,0,15,9,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e44831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step114495 : Forces 17 181 16 [1,3,0,12,14,0,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145272⟩, True.intro⟩, True.intro⟩, step145273⟩, True.intro⟩, step145274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145275⟩, step145276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114496 : Forces 17 181 16 [1,3,0,12,14,0,10,0,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac20d58d6a8cae5a0e4c8314398834618830c2),(435,p 0x10a0d60e6accae520e44831439882c518828c2),(869,p 0x990840631818c6),(435,p 0x4c8420318c)] ?_
  decide +kernel

theorem step114497 : Forces 17 181 16 [1,3,0,12,14,0,10,0,0,9,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90756 : Forces 17 181 15 [1,3,0,12,14,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114492⟩, True.intro⟩, True.intro⟩, step114493⟩, True.intro⟩, step114494⟩, step114495⟩, True.intro⟩, True.intro⟩, step114496⟩, step114497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114498 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114499 : Forces 17 181 16 [1,3,15,12,0,14,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step114500 : Forces 17 181 16 [1,3,0,12,15,14,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 49 [(2,p 0x2185062c83146d92d0716830941442083c718838c2),(2,p 0x85b318b18c51754941c420c24418820c2),(1,p 0x85b318b18c5174c841c420c24418820c2),(1,p 0x63184c842018c6)] ?_
  decide +kernel

theorem step145277 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step145278 : Forces 17 181 17 [1,3,16,12,0,14,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step175960 : Forces 17 181 19 [1,3,0,12,16,14,10,15,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175961 : Forces 17 181 19 [1,3,18,12,16,14,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 30 ?_
  decide +kernel

theorem step175962 : Forces 17 181 19 [1,3,0,12,16,14,10,15,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step175963 : Forces 17 181 19 [1,3,0,12,16,14,10,15,0,9,8,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175964 : Forces 17 181 19 [1,3,0,12,16,14,10,15,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step167795 : Forces 17 181 18 [1,3,0,12,16,14,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175962⟩, True.intro⟩, True.intro⟩, step175963⟩, step175964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145279 : Forces 17 181 17 [1,3,0,12,16,14,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167795
  decide +kernel

theorem step145280 : Forces 17 181 17 [1,3,0,12,0,14,10,15,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145281 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145282 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,9,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114501 : Forces 17 181 16 [1,3,0,12,0,14,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145278⟩, True.intro⟩, step145279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145280⟩, True.intro⟩, True.intro⟩, step145281⟩, step145282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114502 : Forces 17 181 16 [1,3,0,12,0,14,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114503 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 101 [(4,p 0x2141ac20d5906a8db25a0e2d062641483c718838c2),(2,p 0x2141ac20d58d6a8cae520e250622394834518828c2),(7,p 0x6b5a4c8420294a1c318818c2),(10,p 0x264210)] ?_
  decide +kernel

theorem step114504 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,9,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(469,p 0x10a0c58e628cae5a0e25062239482c518828c2),(625,p 0x3263165d321071a294824318818c2),(1094,p 0x32631655121071a29481c318818c2),(156,p 0x4c8420294a)] ?_
  decide +kernel

theorem step90757 : Forces 17 181 15 [1,3,0,12,0,14,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114499⟩, True.intro⟩, step114500⟩, True.intro⟩, True.intro⟩, step114501⟩, step114502⟩, True.intro⟩, True.intro⟩, step114503⟩, step114504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114505 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114506 : Forces 17 181 16 [1,3,15,12,0,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step145283 : Forces 17 181 17 [1,3,0,12,15,0,10,14,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145284 : Forces 17 181 17 [1,3,16,12,15,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175965 : Forces 17 181 19 [1,3,0,12,15,16,10,14,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175966 : Forces 17 181 19 [1,3,18,12,15,16,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175967 : Forces 17 181 19 [1,3,0,12,15,16,10,14,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step175968 : Forces 17 181 19 [1,3,0,12,15,16,10,14,0,9,8,18,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step175969 : Forces 17 181 19 [1,3,0,12,15,16,10,14,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step167796 : Forces 17 181 18 [1,3,0,12,15,16,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175967⟩, True.intro⟩, True.intro⟩, step175968⟩, step175969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145285 : Forces 17 181 17 [1,3,0,12,15,16,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167796
  decide +kernel

theorem step145286 : Forces 17 181 17 [1,3,0,12,15,0,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step145287 : Forces 17 181 17 [1,3,0,12,15,0,10,14,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145288 : Forces 17 181 17 [1,3,0,12,15,0,10,14,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114507 : Forces 17 181 16 [1,3,0,12,15,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145284⟩, True.intro⟩, True.intro⟩, step145285⟩, True.intro⟩, True.intro⟩, step145286⟩, True.intro⟩, True.intro⟩, step145287⟩, step145288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145289 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step145290 : Forces 17 181 17 [1,3,16,12,0,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step175970 : Forces 17 181 19 [1,3,0,12,16,15,10,14,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175971 : Forces 17 181 19 [1,3,18,12,16,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175972 : Forces 17 181 19 [1,3,0,12,16,15,10,14,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 41 ?_
  decide +kernel

theorem step175973 : Forces 17 181 19 [1,3,0,12,16,15,10,14,0,9,8,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175974 : Forces 17 181 19 [1,3,0,12,16,15,10,14,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step167797 : Forces 17 181 18 [1,3,0,12,16,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175972⟩, True.intro⟩, True.intro⟩, step175973⟩, step175974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145291 : Forces 17 181 17 [1,3,0,12,16,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167797
  decide +kernel

theorem step145292 : Forces 17 181 17 [1,3,0,12,0,15,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145293 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145294 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,9,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114508 : Forces 17 181 16 [1,3,0,12,0,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145290⟩, True.intro⟩, step145291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145292⟩, True.intro⟩, True.intro⟩, step145293⟩, step145294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114509 : Forces 17 181 16 [1,3,0,12,0,0,10,14,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114510 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114511 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,9,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1250,p 0x3263165494a079a29481c318818c2),(833,p 0x3263164c94a079629481c318818c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step90758 : Forces 17 181 15 [1,3,0,12,0,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114506⟩, True.intro⟩, step114507⟩, step114508⟩, True.intro⟩, True.intro⟩, step114509⟩, True.intro⟩, True.intro⟩, step114510⟩, step114511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90759 : Forces 17 181 15 [1,3,0,12,0,0,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(246,p 0x430a0c590628731264c41cba641483c718838c2),(246,p 0x4309ec58d62863125cb41c9a239482c518828c2),(656,p 0x2164c62c63144c841c79a294824418820c2),(163,p 0xc630421034529418c6),(984,p 0x21081a294a)] ?_
  decide +kernel

theorem step90760 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,9,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51964b41c9a2394834618830c2),(222,p 0x1ed6954c841c79a294824418820c2),(667,p 0x26421034529418c6),(666,p 0x4c8420318c)] ?_
  decide +kernel

theorem step90761 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,9,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x21418b1cc5195cb41c9a239482c518828c2),(476,p 0x1d318b18c51754941c89e314824418820c2),(953,p 0x18c61544841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71723 : Forces 17 181 14 [1,3,0,12,0,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90755⟩, True.intro⟩, step90756⟩, step90757⟩, True.intro⟩, step90758⟩, step90759⟩, True.intro⟩, True.intro⟩, step90760⟩, step90761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53740 : Forces 17 181 13 [1,3,0,12,0,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71723
  decide +kernel

theorem step90762 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,9,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step90763 : Forces 17 181 15 [1,3,14,0,12,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step114512 : Forces 17 181 16 [1,3,0,14,12,0,10,0,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step114513 : Forces 17 181 16 [1,3,15,14,12,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step114514 : Forces 17 181 16 [1,3,0,14,12,15,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x2185062c83146d92d0716830941442083c718838c2),(208,p 0x2164c62caa2420e1c318818c2),(1042,p 0x1d64c62caa2420e1c318818c2),(833,p 0x264210)] ?_
  decide +kernel

theorem step145295 : Forces 17 181 17 [1,3,0,14,12,0,10,15,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145296 : Forces 17 181 17 [1,3,16,14,12,0,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step145297 : Forces 17 181 17 [1,3,0,14,12,16,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step145298 : Forces 17 181 17 [1,3,0,14,12,0,10,15,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145299 : Forces 17 181 17 [1,3,0,14,12,0,10,15,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step145300 : Forces 17 181 17 [1,3,0,14,12,0,10,15,0,9,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x85062c731464b4a05a4e4c8314418834618830c2),(294,p 0x85062c6b1464b4a05a4e4c8314398834518828c2),(98,p 0x84e62c63145cb4a0524e44831431882c518828c2),(1275,p 0xc98c59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step114515 : Forces 17 181 16 [1,3,0,14,12,0,10,15,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145296⟩, True.intro⟩, True.intro⟩, step145297⟩, True.intro⟩, True.intro⟩, step145298⟩, True.intro⟩, True.intro⟩, step145299⟩, step145300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145301 : Forces 17 181 17 [1,3,0,14,12,0,10,0,15,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145302 : Forces 17 181 17 [1,3,16,14,12,0,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071e318a),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step145303 : Forces 17 181 17 [1,3,0,14,12,16,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step145304 : Forces 17 181 17 [1,3,0,14,12,0,10,16,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step145305 : Forces 17 181 17 [1,3,0,14,12,0,10,0,15,9,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145306 : Forces 17 181 17 [1,3,0,14,12,0,10,0,15,9,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e44831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step114516 : Forces 17 181 16 [1,3,0,14,12,0,10,0,15,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145302⟩, True.intro⟩, True.intro⟩, step145303⟩, True.intro⟩, step145304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145305⟩, step145306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114517 : Forces 17 181 16 [1,3,0,14,12,0,10,0,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac20d58d6a8cae5a0e4c8314398834618830c2),(435,p 0x10a0d60e6accae520e44831439882c518828c2),(869,p 0x990840631818c6),(435,p 0x4c8420318c)] ?_
  decide +kernel

theorem step114518 : Forces 17 181 16 [1,3,0,14,12,0,10,0,0,9,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90764 : Forces 17 181 15 [1,3,0,14,12,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114513⟩, True.intro⟩, True.intro⟩, step114514⟩, True.intro⟩, step114515⟩, step114516⟩, True.intro⟩, True.intro⟩, step114517⟩, step114518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90765 : Forces 17 181 15 [1,3,0,0,12,14,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 10008 [(455,p 0x430a0c590628db25a0e2d061482913c718838c2),(909,p 0x759318b2a890838b1c318818c2),(454,p 0x1ad69321081218c6)] ?_
  decide +kernel

theorem step114519 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114520 : Forces 17 181 16 [1,3,15,0,12,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step145307 : Forces 17 181 17 [1,3,0,15,12,0,10,14,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145308 : Forces 17 181 17 [1,3,16,15,12,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175975 : Forces 17 181 19 [1,3,0,15,12,16,10,14,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175976 : Forces 17 181 19 [1,3,18,15,12,16,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175977 : Forces 17 181 19 [1,3,0,15,12,16,10,14,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step175978 : Forces 17 181 19 [1,3,0,15,12,16,10,14,0,9,8,18,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step175979 : Forces 17 181 19 [1,3,0,15,12,16,10,14,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step167798 : Forces 17 181 18 [1,3,0,15,12,16,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175977⟩, True.intro⟩, True.intro⟩, step175978⟩, step175979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145309 : Forces 17 181 17 [1,3,0,15,12,16,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167798
  decide +kernel

theorem step175980 : Forces 17 181 19 [1,3,0,15,12,0,10,14,16,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step175981 : Forces 17 181 19 [1,3,18,15,12,0,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step175982 : Forces 17 181 19 [1,3,0,15,12,18,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step175983 : Forces 17 181 19 [1,3,0,15,12,0,10,14,16,9,8,18,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5444831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step175984 : Forces 17 181 19 [1,3,0,15,12,0,10,14,16,9,8,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step167799 : Forces 17 181 18 [1,3,0,15,12,0,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175981⟩, True.intro⟩, True.intro⟩, step175982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175983⟩, step175984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145310 : Forces 17 181 17 [1,3,0,15,12,0,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167799
  decide +kernel

theorem step145311 : Forces 17 181 17 [1,3,0,15,12,0,10,14,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145312 : Forces 17 181 17 [1,3,0,15,12,0,10,14,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114521 : Forces 17 181 16 [1,3,0,15,12,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145308⟩, True.intro⟩, True.intro⟩, step145309⟩, True.intro⟩, True.intro⟩, step145310⟩, True.intro⟩, True.intro⟩, step145311⟩, step145312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145313 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step145314 : Forces 17 181 17 [1,3,16,0,12,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step175985 : Forces 17 181 19 [1,3,0,16,12,15,10,14,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175986 : Forces 17 181 19 [1,3,18,16,12,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 37 ?_
  decide +kernel

theorem step175987 : Forces 17 181 19 [1,3,0,16,12,15,10,14,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step175988 : Forces 17 181 19 [1,3,0,16,12,15,10,14,0,9,8,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175989 : Forces 17 181 19 [1,3,0,16,12,15,10,14,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step167800 : Forces 17 181 18 [1,3,0,16,12,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175987⟩, True.intro⟩, True.intro⟩, step175988⟩, step175989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145315 : Forces 17 181 17 [1,3,0,16,12,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167800
  decide +kernel

theorem step145316 : Forces 17 181 17 [1,3,0,0,12,15,10,14,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145317 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145318 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114522 : Forces 17 181 16 [1,3,0,0,12,15,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145314⟩, step145315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145316⟩, True.intro⟩, True.intro⟩, step145317⟩, step145318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114523 : Forces 17 181 16 [1,3,0,0,12,0,10,14,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114524 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10007 [(541,p 0x2141ac20d5906a8d98940b49ca92629134618830c2),(810,p 0x6b5a25290c63091c318818c2),(1081,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step114525 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,9,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90766 : Forces 17 181 15 [1,3,0,0,12,0,10,14,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114520⟩, step114521⟩, True.intro⟩, step114522⟩, True.intro⟩, True.intro⟩, step114523⟩, True.intro⟩, True.intro⟩, step114524⟩, step114525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114526 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114527 : Forces 17 181 16 [1,3,15,0,12,0,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step145319 : Forces 17 181 17 [1,3,0,15,12,0,10,0,14,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145320 : Forces 17 181 17 [1,3,16,15,12,0,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step175990 : Forces 17 181 19 [1,3,0,15,12,16,10,0,14,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step175991 : Forces 17 181 19 [1,3,18,15,12,16,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304210)] ?_
  decide +kernel

theorem step175992 : Forces 17 181 19 [1,3,0,15,12,16,10,18,14,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 28 ?_
  decide +kernel

theorem step175993 : Forces 17 181 19 [1,3,0,15,12,16,10,0,14,9,8,18,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step175994 : Forces 17 181 19 [1,3,0,15,12,16,10,0,14,9,8,0,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167801 : Forces 17 181 18 [1,3,0,15,12,16,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175993⟩, step175994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145321 : Forces 17 181 17 [1,3,0,15,12,16,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167801
  decide +kernel

theorem step175995 : Forces 17 181 19 [1,3,0,15,12,0,10,16,14,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step175996 : Forces 17 181 19 [1,3,18,15,12,0,10,16,14,9,8,0,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 49 ?_
  decide +kernel

theorem step175997 : Forces 17 181 19 [1,3,0,15,12,18,10,16,14,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step175998 : Forces 17 181 19 [1,3,0,15,12,0,10,16,14,9,8,18,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step175999 : Forces 17 181 19 [1,3,0,15,12,0,10,16,14,9,8,0,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167802 : Forces 17 181 18 [1,3,0,15,12,0,10,16,14,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175996⟩, True.intro⟩, True.intro⟩, step175997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175998⟩, step175999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145322 : Forces 17 181 17 [1,3,0,15,12,0,10,16,14,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167802
  decide +kernel

theorem step145323 : Forces 17 181 17 [1,3,0,15,12,0,10,0,14,9,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b0835635aa2e5a0e4c8314398834518828c2),(435,p 0x42835839ab2e520e44731439882c518828c2),(1739,p 0x10840631818c6)] ?_
  decide +kernel

theorem step145324 : Forces 17 181 17 [1,3,0,15,12,0,10,0,14,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114528 : Forces 17 181 16 [1,3,0,15,12,0,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145320⟩, True.intro⟩, True.intro⟩, step145321⟩, True.intro⟩, step145322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145323⟩, step145324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114529 : Forces 17 181 16 [1,3,0,0,12,15,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2185062c83143989325a0e2d061482913c718838c2),(186,p 0x2164c62c990838b1c318818c2),(1296,p 0x1d64c62c890838b1c318818c2),(555,p 0x84202108)] ?_
  decide +kernel

theorem step114530 : Forces 17 181 16 [1,3,0,0,12,0,10,15,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x8613d8b1ac50c624990628f2c518828c2),(833,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114531 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,9,8,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114532 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,9,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c990628f2c518828c2),(1250,p 0x3263164c841c78c628b1c318818c2),(833,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90767 : Forces 17 181 15 [1,3,0,0,12,0,10,0,14,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114527⟩, step114528⟩, True.intro⟩, step114529⟩, True.intro⟩, step114530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114531⟩, step114532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90768 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,9,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x42835841ab20d51b64c41ca9262913c718838c2),(334,p 0x42835841ab1ad5195cb41c990628f2c518828c2),(500,p 0x1321080c63091c318818c2),(500,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step90769 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,9,8,0,14,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x21418b1cc5195cb41c990628f2c518828c2),(1111,p 0xc98c59544841c78c62891c318818c2),(1666,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step71724 : Forces 17 181 14 [1,3,0,0,12,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90763⟩, step90764⟩, True.intro⟩, step90765⟩, True.intro⟩, step90766⟩, step90767⟩, True.intro⟩, True.intro⟩, step90768⟩, step90769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53741 : Forces 17 181 13 [1,3,0,0,12,0,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71724
  decide +kernel

theorem step53742 : Forces 17 181 13 [1,3,0,0,0,12,10,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(217,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(218,p 0x861418b20c51b64b41c5a0c4d13c618830c2),(435,p 0x85b318b18c51754941c420c3cd24418820c2),(434,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

end Pure17L181
