import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4402 : Forces 15 137 11 [1,3,0,6,0,8,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e622394834518828c2),(2,p 0x3aeaeb94941320e61e314824418820c2),(2,p 0xeaeaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step4403 : Forces 15 137 11 [1,3,10,6,0,8,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d64b4a0a9273111ca40c51852882942),(2,p 0x3aeaeb94941320e61e3148),(2,p 0xeaeaaa4a50447398314a)] ?_
  decide +kernel

theorem step4404 : Forces 15 137 11 [1,3,0,6,10,8,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4405 : Forces 15 137 11 [1,3,0,6,0,8,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step9581 : Forces 15 137 12 [1,3,0,6,0,8,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step9582 : Forces 15 137 12 [1,3,11,6,0,8,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a4911ce61a2948)] ?_
  decide +kernel

theorem step9583 : Forces 15 137 12 [1,3,0,6,11,8,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step9584 : Forces 15 137 12 [1,3,0,6,0,8,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18436 : Forces 15 137 13 [1,3,0,6,0,8,0,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18437 : Forces 15 137 13 [1,3,12,6,0,8,0,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step18438 : Forces 15 137 13 [1,3,0,6,12,8,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x75d396a18b48b5a0a94730939441c834618830c2),(2,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step18439 : Forces 15 137 13 [1,3,0,6,0,8,12,9,10,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step18440 : Forces 15 137 13 [1,3,0,6,0,8,0,9,10,11,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18441 : Forces 15 137 13 [1,3,0,6,0,8,0,9,10,11,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9585 : Forces 15 137 12 [1,3,0,6,0,8,0,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step18436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18437⟩, True.intro⟩, step18438⟩, True.intro⟩, step18439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18440⟩, step18441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9586 : Forces 15 137 12 [1,3,0,6,0,8,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9587 : Forces 15 137 12 [1,3,0,6,0,8,0,9,10,0,0,11,5,2] [] Required := by
  refine priced 9997 [(238,p 0x75d394918a41528e626414834618830c2),(238,p 0x75d394916a41528e626414834618830c2),(714,p 0x757294914a41320e61a314824418820c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step4406 : Forces 15 137 11 [1,3,0,6,0,8,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9582⟩, True.intro⟩, step9583⟩, True.intro⟩, step9584⟩, True.intro⟩, True.intro⟩, step9585⟩, step9586⟩, step9587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9588 : Forces 15 137 12 [1,3,0,6,0,8,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9589 : Forces 15 137 12 [1,3,11,6,0,8,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0xeba72d464b4a0a9273111ca40c51852882942),(270,p 0x7592d6a2a5250448398314a),(270,p 0x1d2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step9590 : Forces 15 137 12 [1,3,0,6,11,8,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step18442 : Forces 15 137 13 [1,3,0,6,0,8,11,9,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step18443 : Forces 15 137 13 [1,3,12,6,0,8,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51525281a2948)] ?_
  decide +kernel

theorem step18444 : Forces 15 137 13 [1,3,0,6,12,8,11,9,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step18445 : Forces 15 137 13 [1,3,0,6,0,8,11,9,12,10,0,0,5,2] [] Required := by
  refine priced 10000 [(571,p 0x1d74e5a862d22d6822414834518828c2),(286,p 0xeba62d42d691e314824418820c2),(429,p 0x75b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step18446 : Forces 15 137 13 [1,3,0,6,0,8,11,9,0,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0524e252622394834518828c2),(1,p 0x1d398b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step18447 : Forces 15 137 13 [1,3,0,6,0,8,11,9,0,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step9591 : Forces 15 137 12 [1,3,0,6,0,8,11,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18443⟩, True.intro⟩, step18444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18445⟩, True.intro⟩, step18446⟩, step18447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18448 : Forces 15 137 13 [1,3,0,6,0,8,0,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18449 : Forces 15 137 13 [1,3,12,6,0,8,0,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step18450 : Forces 15 137 13 [1,3,0,6,12,8,0,9,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step18451 : Forces 15 137 13 [1,3,0,6,0,8,12,9,11,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step18452 : Forces 15 137 13 [1,3,0,6,0,8,0,9,11,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step28967 : Forces 15 137 14 [1,3,0,6,0,8,0,9,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28968 : Forces 15 137 14 [1,3,13,6,0,8,0,9,11,10,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step28969 : Forces 15 137 14 [1,3,0,6,13,8,0,9,11,10,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step28970 : Forces 15 137 14 [1,3,0,6,0,8,13,9,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step28971 : Forces 15 137 14 [1,3,0,6,0,8,0,9,11,10,13,12,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step18453 : Forces 15 137 13 [1,3,0,6,0,8,0,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step28967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28968⟩, True.intro⟩, step28969⟩, True.intro⟩, step28970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9592 : Forces 15 137 12 [1,3,0,6,0,8,0,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18449⟩, True.intro⟩, step18450⟩, True.intro⟩, step18451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18452⟩, step18453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9593 : Forces 15 137 12 [1,3,0,6,0,8,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0x74e62cb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step18454 : Forces 15 137 13 [1,3,0,6,0,8,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18455 : Forces 15 137 13 [1,3,12,6,0,8,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18456 : Forces 15 137 13 [1,3,0,6,12,8,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step28972 : Forces 15 137 14 [1,3,0,6,0,8,12,9,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28973 : Forces 15 137 14 [1,3,13,6,0,8,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28974 : Forces 15 137 14 [1,3,0,6,13,8,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step35605 : Forces 15 137 15 [1,3,0,6,0,8,12,9,13,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35606 : Forces 15 137 15 [1,3,14,6,0,8,12,9,13,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35607 : Forces 15 137 15 [1,3,0,6,14,8,12,9,13,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step35608 : Forces 15 137 15 [1,3,0,6,0,8,12,9,13,10,14,11,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step28975 : Forces 15 137 14 [1,3,0,6,0,8,12,9,13,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step35605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35606⟩, True.intro⟩, step35607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28976 : Forces 15 137 14 [1,3,0,6,0,8,12,9,0,10,13,11,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step18457 : Forces 15 137 13 [1,3,0,6,0,8,12,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step28972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28973⟩, True.intro⟩, step28974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28975⟩, True.intro⟩, step28976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28977 : Forces 15 137 14 [1,3,0,6,0,8,0,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28978 : Forces 15 137 14 [1,3,13,6,0,8,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28979 : Forces 15 137 14 [1,3,0,6,13,8,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step28980 : Forces 15 137 14 [1,3,0,6,0,8,13,9,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step28981 : Forces 15 137 14 [1,3,0,6,0,8,0,9,12,10,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step18458 : Forces 15 137 13 [1,3,0,6,0,8,0,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step28977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28978⟩, True.intro⟩, step28979⟩, True.intro⟩, step28980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18459 : Forces 15 137 13 [1,3,0,6,0,8,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 10003 [(164,p 0xe96941528e626414834618830c2),(164,p 0xc96941524e622394834518828c2),(164,p 0xc96941524e61e394834518828c2),(273,p 0xb94941524e61e39482c518828c2),(55,p 0xb94941524e61e394824418820c2),(328,p 0xa94941320e61a314824418820c2),(163,p 0x94a439ce)] ?_
  decide +kernel

theorem step9594 : Forces 15 137 12 [1,3,0,6,0,8,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step18454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18455⟩, True.intro⟩, step18456⟩, True.intro⟩, step18457⟩, True.intro⟩, step18458⟩, True.intro⟩, step18459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4407 : Forces 15 137 11 [1,3,0,6,0,8,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9589⟩, True.intro⟩, step9590⟩, True.intro⟩, step9591⟩, True.intro⟩, step9592⟩, True.intro⟩, step9593⟩, step9594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4408 : Forces 15 137 11 [1,3,0,6,0,8,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9595 : Forces 15 137 12 [1,3,0,6,0,8,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9596 : Forces 15 137 12 [1,3,11,6,0,8,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9597 : Forces 15 137 12 [1,3,0,6,11,8,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step9598 : Forces 15 137 12 [1,3,0,6,0,8,11,9,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d64b4a0524e29262241482c518828c2),(953,p 0x3abaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step9599 : Forces 15 137 12 [1,3,0,6,0,8,0,9,11,0,0,10,5,2] [] Required := by
  refine priced 9997 [(238,p 0x75d394918a41528e626414834618830c2),(238,p 0x75d394916a41528e626414834618830c2),(714,p 0x757294914a41320e61a314824418820c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step18460 : Forces 15 137 13 [1,3,0,6,0,8,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18461 : Forces 15 137 13 [1,3,12,6,0,8,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18462 : Forces 15 137 13 [1,3,0,6,12,8,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step18463 : Forces 15 137 13 [1,3,0,6,0,8,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(455,p 0x3a72d464b4a0524e292622414834518828c2),(454,p 0x1d316a2a525025271e314824418820c2),(455,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step28982 : Forces 15 137 14 [1,3,0,6,0,8,0,9,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28983 : Forces 15 137 14 [1,3,13,6,0,8,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28984 : Forces 15 137 14 [1,3,0,6,13,8,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step28985 : Forces 15 137 14 [1,3,0,6,0,8,13,9,12,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step28986 : Forces 15 137 14 [1,3,0,6,0,8,0,9,12,11,13,10,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step18464 : Forces 15 137 13 [1,3,0,6,0,8,0,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step28982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28983⟩, True.intro⟩, step28984⟩, True.intro⟩, step28985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18465 : Forces 15 137 13 [1,3,0,6,0,8,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 10003 [(164,p 0xe96941528e626414834618830c2),(164,p 0xc96941524e622394834518828c2),(164,p 0xc96941524e61e394834518828c2),(273,p 0xb94941524e61e39482c518828c2),(55,p 0xb94941524e61e394824418820c2),(328,p 0xa94941320e61a314824418820c2),(163,p 0x94a439ce)] ?_
  decide +kernel

theorem step9600 : Forces 15 137 12 [1,3,0,6,0,8,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step18460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18461⟩, True.intro⟩, step18462⟩, True.intro⟩, step18463⟩, True.intro⟩, step18464⟩, True.intro⟩, step18465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9601 : Forces 15 137 12 [1,3,0,6,0,8,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step4409 : Forces 15 137 11 [1,3,0,6,0,8,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9596⟩, True.intro⟩, step9597⟩, True.intro⟩, step9598⟩, True.intro⟩, step9599⟩, step9600⟩, step9601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2188 : Forces 15 137 10 [1,3,0,6,0,8,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4403⟩, True.intro⟩, step4404⟩, True.intro⟩, step4405⟩, True.intro⟩, step4406⟩, step4407⟩, step4408⟩, step4409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4410 : Forces 15 137 11 [1,3,0,6,0,8,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e622394834518828c2),(2,p 0x3aeae5a9255320e61e314824418820c2),(2,p 0xeaea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step4411 : Forces 15 137 11 [1,3,10,6,0,8,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492ea9273111ca40c51852882942),(2,p 0x3aeae5a9255320e61e3148),(2,p 0xeaea94a493447398314a)] ?_
  decide +kernel

theorem step4412 : Forces 15 137 11 [1,3,0,6,10,8,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(115,p 0x1d75d39492ea94730939449c83c718838c2),(46,p 0x1d75d31492ea92730839439c834618830c2),(665,p 0x1d75d31492ea92730839439c834518828c2),(46,p 0x1d7572d492a992730839439c834518828c2),(22,p 0x1d7572d492a992730839439c82c518828c2),(46,p 0x1d7572d492a990730739439c82c518828c2)] ?_
  decide +kernel

theorem step9602 : Forces 15 137 12 [1,3,0,6,0,8,10,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9603 : Forces 15 137 12 [1,3,11,6,0,8,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(37,p 0xebae9ca4972d0716831524a41051872883942),(224,p 0xebae9ca49729071483111ca40e51872883942),(1061,p 0x1d7572d492a4a0e21061e3148),(168,p 0x3abaa52924c841c314a)] ?_
  decide +kernel

theorem step9604 : Forces 15 137 12 [1,3,0,6,11,8,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step9605 : Forces 15 137 12 [1,3,0,6,0,8,10,11,9,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3aeae5a9229481e394824418820c2)] ?_
  decide +kernel

theorem step18466 : Forces 15 137 13 [1,3,0,6,0,8,10,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18467 : Forces 15 137 13 [1,3,12,6,0,8,10,0,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step18468 : Forces 15 137 13 [1,3,0,6,12,8,10,0,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step18469 : Forces 15 137 13 [1,3,0,6,0,8,10,12,9,11,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(1000,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step18470 : Forces 15 137 13 [1,3,0,6,0,8,10,0,9,11,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28987 : Forces 15 137 14 [1,3,0,6,0,8,10,0,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28988 : Forces 15 137 14 [1,3,13,6,0,8,10,0,9,11,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step28989 : Forces 15 137 14 [1,3,0,6,13,8,10,0,9,11,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35609 : Forces 15 137 15 [1,3,0,6,0,8,10,13,9,11,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35610 : Forces 15 137 15 [1,3,14,6,0,8,10,13,9,11,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35611 : Forces 15 137 15 [1,3,0,6,14,8,10,13,9,11,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35612 : Forces 15 137 15 [1,3,0,6,0,8,10,13,9,11,14,12,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step28990 : Forces 15 137 14 [1,3,0,6,0,8,10,13,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step35609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35610⟩, True.intro⟩, step35611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28991 : Forces 15 137 14 [1,3,0,6,0,8,10,0,9,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18471 : Forces 15 137 13 [1,3,0,6,0,8,10,0,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step28987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28988⟩, True.intro⟩, step28989⟩, True.intro⟩, True.intro⟩, step28990⟩, True.intro⟩, True.intro⟩, step28991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9606 : Forces 15 137 12 [1,3,0,6,0,8,10,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step18466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18467⟩, True.intro⟩, step18468⟩, True.intro⟩, True.intro⟩, step18469⟩, True.intro⟩, True.intro⟩, step18470⟩, step18471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9607 : Forces 15 137 12 [1,3,0,6,0,8,10,0,9,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9608 : Forces 15 137 12 [1,3,0,6,0,8,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step4413 : Forces 15 137 11 [1,3,0,6,0,8,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9603⟩, True.intro⟩, step9604⟩, True.intro⟩, True.intro⟩, step9605⟩, True.intro⟩, step9606⟩, step9607⟩, step9608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9609 : Forces 15 137 12 [1,3,0,6,0,8,0,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step9610 : Forces 15 137 12 [1,3,11,6,0,8,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a4911ce61a2948)] ?_
  decide +kernel

theorem step9611 : Forces 15 137 12 [1,3,0,6,11,8,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step9612 : Forces 15 137 12 [1,3,0,6,0,8,11,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18472 : Forces 15 137 13 [1,3,0,6,0,8,0,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18473 : Forces 15 137 13 [1,3,12,6,0,8,0,10,9,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step18474 : Forces 15 137 13 [1,3,0,6,12,8,0,10,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step18475 : Forces 15 137 13 [1,3,0,6,0,8,12,10,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step18476 : Forces 15 137 13 [1,3,0,6,0,8,0,10,9,11,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18477 : Forces 15 137 13 [1,3,0,6,0,8,0,10,9,11,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9613 : Forces 15 137 12 [1,3,0,6,0,8,0,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step18472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18473⟩, True.intro⟩, step18474⟩, True.intro⟩, step18475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18476⟩, step18477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9614 : Forces 15 137 12 [1,3,0,6,0,8,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9615 : Forces 15 137 12 [1,3,0,6,0,8,0,10,9,0,0,11,5,2] [] Required := by
  refine priced 9997 [(238,p 0x75d394918a41528e626414834618830c2),(238,p 0x75d394916a41528e626414834618830c2),(714,p 0x757294914a41320e61a314824418820c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step4414 : Forces 15 137 11 [1,3,0,6,0,8,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9610⟩, True.intro⟩, step9611⟩, True.intro⟩, step9612⟩, True.intro⟩, True.intro⟩, step9613⟩, step9614⟩, step9615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9616 : Forces 15 137 12 [1,3,0,6,0,8,0,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step9617 : Forces 15 137 12 [1,3,11,6,0,8,0,0,9,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad44d11ce61a2948)] ?_
  decide +kernel

theorem step9618 : Forces 15 137 12 [1,3,0,6,11,8,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step9619 : Forces 15 137 12 [1,3,0,6,0,8,11,0,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18478 : Forces 15 137 13 [1,3,0,6,0,8,0,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18479 : Forces 15 137 13 [1,3,12,6,0,8,0,11,9,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step18480 : Forces 15 137 13 [1,3,0,6,12,8,0,11,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step18481 : Forces 15 137 13 [1,3,0,6,0,8,12,11,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step18482 : Forces 15 137 13 [1,3,0,6,0,8,0,11,9,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18483 : Forces 15 137 13 [1,3,0,6,0,8,0,11,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step9620 : Forces 15 137 12 [1,3,0,6,0,8,0,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18479⟩, True.intro⟩, step18480⟩, True.intro⟩, step18481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18482⟩, step18483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9621 : Forces 15 137 12 [1,3,0,6,0,8,0,0,9,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125d524e622394834518828c2),(1,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step18484 : Forces 15 137 13 [1,3,0,6,0,8,0,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18485 : Forces 15 137 13 [1,3,12,6,0,8,0,0,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18486 : Forces 15 137 13 [1,3,0,6,12,8,0,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step28992 : Forces 15 137 14 [1,3,0,6,0,8,12,0,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28993 : Forces 15 137 14 [1,3,13,6,0,8,12,0,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28994 : Forces 15 137 14 [1,3,0,6,13,8,12,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35613 : Forces 15 137 15 [1,3,0,6,0,8,12,13,9,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35614 : Forces 15 137 15 [1,3,14,6,0,8,12,13,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35615 : Forces 15 137 15 [1,3,0,6,14,8,12,13,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step35616 : Forces 15 137 15 [1,3,0,6,0,8,12,13,9,10,14,11,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step28995 : Forces 15 137 14 [1,3,0,6,0,8,12,13,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step35613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35614⟩, True.intro⟩, step35615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28996 : Forces 15 137 14 [1,3,0,6,0,8,12,0,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18487 : Forces 15 137 13 [1,3,0,6,0,8,12,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step28992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28993⟩, True.intro⟩, step28994⟩, True.intro⟩, True.intro⟩, step28995⟩, True.intro⟩, True.intro⟩, step28996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28997 : Forces 15 137 14 [1,3,0,6,0,8,0,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28998 : Forces 15 137 14 [1,3,13,6,0,8,0,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28999 : Forces 15 137 14 [1,3,0,6,13,8,0,12,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29000 : Forces 15 137 14 [1,3,0,6,0,8,13,12,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29001 : Forces 15 137 14 [1,3,0,6,0,8,0,12,9,10,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step18488 : Forces 15 137 13 [1,3,0,6,0,8,0,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step28997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28998⟩, True.intro⟩, step28999⟩, True.intro⟩, step29000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18489 : Forces 15 137 13 [1,3,0,6,0,8,0,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9622 : Forces 15 137 12 [1,3,0,6,0,8,0,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step18484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18485⟩, True.intro⟩, step18486⟩, True.intro⟩, step18487⟩, step18488⟩, True.intro⟩, True.intro⟩, step18489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4415 : Forces 15 137 11 [1,3,0,6,0,8,0,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9617⟩, True.intro⟩, step9618⟩, True.intro⟩, step9619⟩, step9620⟩, True.intro⟩, True.intro⟩, step9621⟩, step9622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4416 : Forces 15 137 11 [1,3,0,6,0,8,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d524e622394834518828c2),(1,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step9623 : Forces 15 137 12 [1,3,0,6,0,8,0,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step9624 : Forces 15 137 12 [1,3,11,6,0,8,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9625 : Forces 15 137 12 [1,3,0,6,11,8,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step18490 : Forces 15 137 13 [1,3,0,6,0,8,11,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18491 : Forces 15 137 13 [1,3,12,6,0,8,11,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18492 : Forces 15 137 13 [1,3,0,6,12,8,11,0,9,0,0,10,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step18493 : Forces 15 137 13 [1,3,0,6,0,8,11,12,9,0,0,10,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29002 : Forces 15 137 14 [1,3,0,6,0,8,11,0,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29003 : Forces 15 137 14 [1,3,13,6,0,8,11,0,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29004 : Forces 15 137 14 [1,3,0,6,13,8,11,0,9,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step35617 : Forces 15 137 15 [1,3,0,6,0,8,11,13,9,12,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35618 : Forces 15 137 15 [1,3,14,6,0,8,11,13,9,12,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35619 : Forces 15 137 15 [1,3,0,6,14,8,11,13,9,12,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step35620 : Forces 15 137 15 [1,3,0,6,0,8,11,13,9,12,14,10,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step29005 : Forces 15 137 14 [1,3,0,6,0,8,11,13,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step35617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35618⟩, True.intro⟩, step35619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29006 : Forces 15 137 14 [1,3,0,6,0,8,11,0,9,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18494 : Forces 15 137 13 [1,3,0,6,0,8,11,0,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step29002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29003⟩, True.intro⟩, step29004⟩, True.intro⟩, True.intro⟩, step29005⟩, True.intro⟩, True.intro⟩, step29006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18495 : Forces 15 137 13 [1,3,0,6,0,8,11,0,9,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9626 : Forces 15 137 12 [1,3,0,6,0,8,11,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18491⟩, True.intro⟩, step18492⟩, True.intro⟩, True.intro⟩, step18493⟩, True.intro⟩, step18494⟩, step18495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18496 : Forces 15 137 13 [1,3,0,6,0,8,0,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18497 : Forces 15 137 13 [1,3,12,6,0,8,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18498 : Forces 15 137 13 [1,3,0,6,12,8,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step18499 : Forces 15 137 13 [1,3,0,6,0,8,12,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step29007 : Forces 15 137 14 [1,3,0,6,0,8,0,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29008 : Forces 15 137 14 [1,3,13,6,0,8,0,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29009 : Forces 15 137 14 [1,3,0,6,13,8,0,11,9,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step29010 : Forces 15 137 14 [1,3,0,6,0,8,13,11,9,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29011 : Forces 15 137 14 [1,3,0,6,0,8,0,11,9,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18500 : Forces 15 137 13 [1,3,0,6,0,8,0,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step29007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29008⟩, True.intro⟩, step29009⟩, True.intro⟩, step29010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18501 : Forces 15 137 13 [1,3,0,6,0,8,0,11,9,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9627 : Forces 15 137 12 [1,3,0,6,0,8,0,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18497⟩, True.intro⟩, step18498⟩, True.intro⟩, step18499⟩, True.intro⟩, True.intro⟩, step18500⟩, step18501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18502 : Forces 15 137 13 [1,3,0,6,0,8,0,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18503 : Forces 15 137 13 [1,3,12,6,0,8,0,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18504 : Forces 15 137 13 [1,3,0,6,12,8,0,0,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step18505 : Forces 15 137 13 [1,3,0,6,0,8,12,0,9,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step29012 : Forces 15 137 14 [1,3,0,6,0,8,0,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29013 : Forces 15 137 14 [1,3,13,6,0,8,0,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29014 : Forces 15 137 14 [1,3,0,6,13,8,0,12,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step29015 : Forces 15 137 14 [1,3,0,6,0,8,13,12,9,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29016 : Forces 15 137 14 [1,3,0,6,0,8,0,12,9,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18506 : Forces 15 137 13 [1,3,0,6,0,8,0,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step29012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29013⟩, True.intro⟩, step29014⟩, True.intro⟩, step29015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18507 : Forces 15 137 13 [1,3,0,6,0,8,0,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9628 : Forces 15 137 12 [1,3,0,6,0,8,0,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step18502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18503⟩, True.intro⟩, step18504⟩, True.intro⟩, step18505⟩, step18506⟩, True.intro⟩, True.intro⟩, step18507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9629 : Forces 15 137 12 [1,3,0,6,0,8,0,0,9,0,11,10,5,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4417 : Forces 15 137 11 [1,3,0,6,0,8,0,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9624⟩, True.intro⟩, step9625⟩, True.intro⟩, step9626⟩, step9627⟩, True.intro⟩, step9628⟩, step9629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2189 : Forces 15 137 10 [1,3,0,6,0,8,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4411⟩, True.intro⟩, step4412⟩, True.intro⟩, step4413⟩, step4414⟩, True.intro⟩, step4415⟩, step4416⟩, step4417⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
