import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4962 : Forces 15 137 11 [1,3,0,9,0,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e622394834518828c2),(2,p 0x3aeaeb94941320e61e314824418820c2),(2,p 0xeaeaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step4963 : Forces 15 137 11 [1,3,10,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abaea9294111ce61a2948)] ?_
  decide +kernel

theorem step4964 : Forces 15 137 11 [1,3,0,9,10,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4965 : Forces 15 137 11 [1,3,0,9,0,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step11072 : Forces 15 137 12 [1,3,0,9,0,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step11073 : Forces 15 137 12 [1,3,11,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x3aeae5a9229482641cc3c62902946),(416,p 0x3aeae5a9229482641cc3462902946),(417,p 0x3acae5a9229482641cc3462902946),(417,p 0x1d6572d4914a41320e61a3148),(416,p 0x1d657294914a4111ce61a3148)] ?_
  decide +kernel

theorem step11074 : Forces 15 137 12 [1,3,0,9,11,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xebae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step11075 : Forces 15 137 12 [1,3,0,9,0,6,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xebae9ca48c5205a8e29462a49483c718838c2),(1111,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step20662 : Forces 15 137 13 [1,3,0,9,0,6,0,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20663 : Forces 15 137 13 [1,3,12,9,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step20664 : Forces 15 137 13 [1,3,0,9,12,6,0,8,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step20665 : Forces 15 137 13 [1,3,0,9,0,6,12,8,10,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20666 : Forces 15 137 13 [1,3,0,9,0,6,0,8,10,11,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step30492 : Forces 15 137 14 [1,3,0,9,0,6,0,8,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30493 : Forces 15 137 14 [1,3,13,9,0,6,0,8,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30494 : Forces 15 137 14 [1,3,0,9,13,6,0,8,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30495 : Forces 15 137 14 [1,3,0,9,0,6,13,8,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step30496 : Forces 15 137 14 [1,3,0,9,0,6,0,8,10,11,13,12,5,2] [] Required := by
  refine priced 10003 [(164,p 0x1528e626414834618830c2),(164,p 0x1524e622394834518828c2),(164,p 0x1524e61e394834518828c2),(273,p 0x1524e61e39482c518828c2),(55,p 0x1524e61e394824418820c2),(328,p 0x1320e61a314824418820c2),(163,p 0x39ce)] ?_
  decide +kernel

theorem step20667 : Forces 15 137 13 [1,3,0,9,0,6,0,8,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step30492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30493⟩, True.intro⟩, step30494⟩, True.intro⟩, step30495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11076 : Forces 15 137 12 [1,3,0,9,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20663⟩, True.intro⟩, step20664⟩, True.intro⟩, step20665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20666⟩, step20667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11077 : Forces 15 137 12 [1,3,0,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11078 : Forces 15 137 12 [1,3,0,9,0,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4966 : Forces 15 137 11 [1,3,0,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11073⟩, True.intro⟩, step11074⟩, True.intro⟩, step11075⟩, True.intro⟩, True.intro⟩, step11076⟩, step11077⟩, step11078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11079 : Forces 15 137 12 [1,3,0,9,0,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11080 : Forces 15 137 12 [1,3,11,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1d64b5a8a92941120e61a3148)] ?_
  decide +kernel

theorem step11081 : Forces 15 137 12 [1,3,0,9,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11082 : Forces 15 137 12 [1,3,0,9,0,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d464b4a0524e292622414834618830c2),(583,p 0xeba62d45ca4a04a4e25261e314824418820c2),(83,p 0xeba62d454a4a04a4e25261e314824418820c2),(84,p 0x75d316a2a525025271e314824418820c2),(83,p 0x75b2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step20668 : Forces 15 137 13 [1,3,0,9,0,6,0,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20669 : Forces 15 137 13 [1,3,12,9,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step20670 : Forces 15 137 13 [1,3,0,9,12,6,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step20671 : Forces 15 137 13 [1,3,0,9,0,6,12,8,11,10,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(1000,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step20672 : Forces 15 137 13 [1,3,0,9,0,6,0,8,11,10,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20673 : Forces 15 137 13 [1,3,0,9,0,6,0,8,11,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11083 : Forces 15 137 12 [1,3,0,9,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20669⟩, True.intro⟩, step20670⟩, True.intro⟩, step20671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20672⟩, step20673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11084 : Forces 15 137 12 [1,3,0,9,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step20674 : Forces 15 137 13 [1,3,0,9,0,6,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20675 : Forces 15 137 13 [1,3,12,9,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20676 : Forces 15 137 13 [1,3,0,9,12,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20677 : Forces 15 137 13 [1,3,0,9,0,6,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30497 : Forces 15 137 14 [1,3,0,9,0,6,0,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30498 : Forces 15 137 14 [1,3,13,9,0,6,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30499 : Forces 15 137 14 [1,3,0,9,13,6,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step36175 : Forces 15 137 15 [1,3,0,9,0,6,13,8,12,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36176 : Forces 15 137 15 [1,3,14,9,0,6,13,8,12,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36177 : Forces 15 137 15 [1,3,0,9,14,6,13,8,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36178 : Forces 15 137 15 [1,3,0,9,0,6,13,8,12,10,14,11,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step30500 : Forces 15 137 14 [1,3,0,9,0,6,13,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step36175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36176⟩, True.intro⟩, step36177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30501 : Forces 15 137 14 [1,3,0,9,0,6,0,8,12,10,13,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x1528e622394834618830c2),(527,p 0x1320e61e314824418820c2),(526,p 0xe738529418c6)] ?_
  decide +kernel

theorem step20678 : Forces 15 137 13 [1,3,0,9,0,6,0,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30498⟩, True.intro⟩, step30499⟩, True.intro⟩, step30500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20679 : Forces 15 137 13 [1,3,0,9,0,6,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(661,p 0xc96941524e622394834518828c2),(23,p 0xb94941524e61e39482c418820c2),(392,p 0xb94941320e61e314824418820c2),(23,p 0xa94941320e61e314824418820c2),(44,p 0xa94941320e61a314824418820c2),(57,p 0xa94941120e61a314824418820c2),(22,p 0xa9294111ce616294824418820c2),(22,p 0xa9294111ce6162948),(45,p 0x29291e39cc),(23,p 0xa4a439ce)] ?_
  decide +kernel

theorem step11085 : Forces 15 137 12 [1,3,0,9,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20675⟩, True.intro⟩, step20676⟩, True.intro⟩, step20677⟩, True.intro⟩, step20678⟩, True.intro⟩, step20679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4967 : Forces 15 137 11 [1,3,0,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11080⟩, True.intro⟩, step11081⟩, True.intro⟩, step11082⟩, True.intro⟩, step11083⟩, True.intro⟩, step11084⟩, step11085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4968 : Forces 15 137 11 [1,3,0,9,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b3ae98941728e626414834618830c2),(1,p 0x1d398b3ac96941524e622394834618830c2),(2,p 0x1d398b3ab96941524e622394834518828c2),(3,p 0x1d398b32b94941320e61e314824418820c2),(3,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step11086 : Forces 15 137 12 [1,3,0,9,0,6,0,8,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11087 : Forces 15 137 12 [1,3,11,9,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step11088 : Forces 15 137 12 [1,3,0,9,11,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step11089 : Forces 15 137 12 [1,3,0,9,0,6,11,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step11090 : Forces 15 137 12 [1,3,0,9,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x75d394918a41528e626414834618830c2),(416,p 0x757294914a41320e61e314824418820c2),(417,p 0x757294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step20680 : Forces 15 137 13 [1,3,0,9,0,6,0,8,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20681 : Forces 15 137 13 [1,3,12,9,0,6,0,8,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20682 : Forces 15 137 13 [1,3,0,9,12,6,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 10000 [(341,p 0x3a72d464b4a0a94730939441c834618830c2),(114,p 0x3a72d464b4a0a92730839439c834618830c2),(340,p 0x3a72d464b4a0a92730839439c834518828c2),(114,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step20683 : Forces 15 137 13 [1,3,0,9,0,6,12,8,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(455,p 0x3a72d464b4a0524e292622414834518828c2),(454,p 0x1d316a2a525025271e314824418820c2),(455,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30502 : Forces 15 137 14 [1,3,0,9,0,6,0,8,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30503 : Forces 15 137 14 [1,3,13,9,0,6,0,8,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30504 : Forces 15 137 14 [1,3,0,9,13,6,0,8,12,11,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d396a18b48b5a0a94730839441c834618830c2),(454,p 0x1d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30505 : Forces 15 137 14 [1,3,0,9,0,6,13,8,12,11,0,10,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(167,p 0x3a62d42d691e314824418820c2),(833,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30506 : Forces 15 137 14 [1,3,0,9,0,6,0,8,12,11,13,10,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step20684 : Forces 15 137 13 [1,3,0,9,0,6,0,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step30502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30503⟩, True.intro⟩, step30504⟩, True.intro⟩, step30505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20685 : Forces 15 137 13 [1,3,0,9,0,6,0,8,0,11,12,10,5,2] [] Required := by
  refine priced 10000 [(661,p 0xc96941524e622394834518828c2),(23,p 0xb94941524e61e39482c418820c2),(392,p 0xb94941320e61e314824418820c2),(23,p 0xa94941320e61e314824418820c2),(44,p 0xa94941320e61a314824418820c2),(57,p 0xa94941120e61a314824418820c2),(22,p 0xa9294111ce616294824418820c2),(22,p 0xa9294111ce6162948),(45,p 0x29291e39cc),(23,p 0xa4a439ce)] ?_
  decide +kernel

theorem step11091 : Forces 15 137 12 [1,3,0,9,0,6,0,8,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step20680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20681⟩, True.intro⟩, step20682⟩, True.intro⟩, step20683⟩, True.intro⟩, step20684⟩, True.intro⟩, step20685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11092 : Forces 15 137 12 [1,3,0,9,0,6,0,8,0,0,11,10,5,2] [] Required := by
  refine priced 9997 [(376,p 0x3ae98941528e626414834618830c2),(54,p 0x3ab94941324e61e314824418820c2),(269,p 0x32b94941320e61e314824418820c2),(215,p 0x32a94941320e61e314824418820c2),(108,p 0x32a92941320e61e314824418820c2),(53,p 0x2ea92941320e61e314824418820c2),(215,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step4969 : Forces 15 137 11 [1,3,0,9,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step11086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11087⟩, True.intro⟩, step11088⟩, True.intro⟩, step11089⟩, True.intro⟩, step11090⟩, step11091⟩, step11092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2330 : Forces 15 137 10 [1,3,0,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4963⟩, True.intro⟩, step4964⟩, True.intro⟩, step4965⟩, True.intro⟩, step4966⟩, step4967⟩, step4968⟩, step4969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4970 : Forces 15 137 11 [1,3,0,0,9,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step4971 : Forces 15 137 11 [1,3,10,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x1d75d64b4a0a92730939468c41862083102),(465,p 0x1d7595ca4a0990730839468a41852082902),(233,p 0xeaeaaa4a504473982108),(1395,p 0x6575494a439ce)] ?_
  decide +kernel

theorem step4972 : Forces 15 137 11 [1,3,0,10,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4973 : Forces 15 137 11 [1,3,0,0,9,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step11093 : Forces 15 137 12 [1,3,0,0,9,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step11094 : Forces 15 137 12 [1,3,11,0,9,6,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step11095 : Forces 15 137 12 [1,3,0,11,9,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xebae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step11096 : Forces 15 137 12 [1,3,0,0,9,6,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step11097 : Forces 15 137 12 [1,3,0,0,9,6,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step20686 : Forces 15 137 13 [1,3,0,0,9,6,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20687 : Forces 15 137 13 [1,3,12,0,9,6,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step20688 : Forces 15 137 13 [1,3,0,12,9,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20689 : Forces 15 137 13 [1,3,0,0,9,6,12,8,10,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20690 : Forces 15 137 13 [1,3,0,0,9,6,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step30507 : Forces 15 137 14 [1,3,0,0,9,6,0,8,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step30508 : Forces 15 137 14 [1,3,13,0,9,6,0,8,10,0,11,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30509 : Forces 15 137 14 [1,3,0,13,9,6,0,8,10,0,11,12,5,2] [] Required := by
  refine collision 3 6 10 13 28 ?_
  decide +kernel

theorem step30510 : Forces 15 137 14 [1,3,0,0,9,6,13,8,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step30511 : Forces 15 137 14 [1,3,0,0,9,6,0,8,10,13,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step20691 : Forces 15 137 13 [1,3,0,0,9,6,0,8,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step30507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30508⟩, step30509⟩, True.intro⟩, True.intro⟩, step30510⟩, True.intro⟩, True.intro⟩, step30511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11098 : Forces 15 137 12 [1,3,0,0,9,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step20686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20687⟩, step20688⟩, True.intro⟩, True.intro⟩, step20689⟩, True.intro⟩, True.intro⟩, step20690⟩, True.intro⟩, step20691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11099 : Forces 15 137 12 [1,3,0,0,9,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4974 : Forces 15 137 11 [1,3,0,0,9,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11094⟩, step11095⟩, True.intro⟩, True.intro⟩, step11096⟩, True.intro⟩, True.intro⟩, step11097⟩, step11098⟩, step11099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11100 : Forces 15 137 12 [1,3,0,0,9,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11101 : Forces 15 137 12 [1,3,11,0,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step11102 : Forces 15 137 12 [1,3,0,11,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11103 : Forces 15 137 12 [1,3,0,0,9,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11104 : Forces 15 137 12 [1,3,0,0,9,6,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step20692 : Forces 15 137 13 [1,3,0,0,9,6,0,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20693 : Forces 15 137 13 [1,3,12,0,9,6,0,8,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step20694 : Forces 15 137 13 [1,3,0,12,9,6,0,8,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step20695 : Forces 15 137 13 [1,3,0,0,9,6,12,8,0,10,11,0,5,2] [] Required := by
  refine priced 9999 [(169,p 0x74e62c731474b4a05a4e292612929134618830c2),(509,p 0x74e62c731464b4a0524e252612928f34618830c2),(395,p 0x74d62ca92940b1c318818c2),(226,p 0x74c62ca9294091c318818c2)] ?_
  decide +kernel

theorem step20696 : Forces 15 137 13 [1,3,0,0,9,6,0,8,12,10,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20697 : Forces 15 137 13 [1,3,0,0,9,6,0,8,0,10,11,12,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11105 : Forces 15 137 12 [1,3,0,0,9,6,0,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step20692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20693⟩, step20694⟩, True.intro⟩, True.intro⟩, step20695⟩, True.intro⟩, step20696⟩, True.intro⟩, True.intro⟩, step20697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20698 : Forces 15 137 13 [1,3,0,0,9,6,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20699 : Forces 15 137 13 [1,3,12,0,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20700 : Forces 15 137 13 [1,3,0,12,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 10000 [(341,p 0x3a72d464b4a0a94730939441c834618830c2),(114,p 0x3a72d464b4a0a92730839439c834618830c2),(340,p 0x3a72d464b4a0a92730839439c834518828c2),(114,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step20701 : Forces 15 137 13 [1,3,0,0,9,6,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step20702 : Forces 15 137 13 [1,3,0,0,9,6,0,8,12,10,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20703 : Forces 15 137 13 [1,3,0,0,9,6,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11106 : Forces 15 137 12 [1,3,0,0,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20699⟩, step20700⟩, True.intro⟩, True.intro⟩, step20701⟩, True.intro⟩, step20702⟩, True.intro⟩, step20703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4975 : Forces 15 137 11 [1,3,0,0,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11101⟩, step11102⟩, True.intro⟩, True.intro⟩, step11103⟩, True.intro⟩, step11104⟩, True.intro⟩, step11105⟩, step11106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11107 : Forces 15 137 12 [1,3,0,0,9,6,0,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11108 : Forces 15 137 12 [1,3,11,0,9,6,0,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step11109 : Forces 15 137 12 [1,3,0,11,9,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11110 : Forces 15 137 12 [1,3,0,0,9,6,11,8,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20704 : Forces 15 137 13 [1,3,0,0,9,6,0,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20705 : Forces 15 137 13 [1,3,12,0,9,6,0,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step20706 : Forces 15 137 13 [1,3,0,12,9,6,0,8,11,0,10,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20707 : Forces 15 137 13 [1,3,0,0,9,6,12,8,11,0,10,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3a731674c5245a90294714a30f34618830c2),(666,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20708 : Forces 15 137 13 [1,3,0,0,9,6,0,8,11,12,10,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20709 : Forces 15 137 13 [1,3,0,0,9,6,0,8,11,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11111 : Forces 15 137 12 [1,3,0,0,9,6,0,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step20704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20705⟩, step20706⟩, True.intro⟩, True.intro⟩, step20707⟩, True.intro⟩, True.intro⟩, step20708⟩, True.intro⟩, step20709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20710 : Forces 15 137 13 [1,3,0,0,9,6,0,8,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20711 : Forces 15 137 13 [1,3,12,0,9,6,0,8,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step20712 : Forces 15 137 13 [1,3,0,12,9,6,0,8,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step20713 : Forces 15 137 13 [1,3,0,0,9,6,12,8,0,11,10,0,5,2] [] Required := by
  refine priced 9999 [(169,p 0x74e62c731474b4a05a4e292612929134618830c2),(509,p 0x74e62c731464b4a0524e252612928f34618830c2),(395,p 0x74d62ca92940b1c318818c2),(226,p 0x74c62ca9294091c318818c2)] ?_
  decide +kernel

theorem step20714 : Forces 15 137 13 [1,3,0,0,9,6,0,8,12,11,10,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20715 : Forces 15 137 13 [1,3,0,0,9,6,0,8,0,11,10,12,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11112 : Forces 15 137 12 [1,3,0,0,9,6,0,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step20710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20711⟩, step20712⟩, True.intro⟩, True.intro⟩, step20713⟩, True.intro⟩, step20714⟩, True.intro⟩, True.intro⟩, step20715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11113 : Forces 15 137 12 [1,3,0,0,9,6,0,8,0,0,10,11,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4976 : Forces 15 137 11 [1,3,0,0,9,6,0,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11108⟩, step11109⟩, True.intro⟩, True.intro⟩, step11110⟩, True.intro⟩, step11111⟩, step11112⟩, True.intro⟩, step11113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4977 : Forces 15 137 11 [1,3,0,0,9,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step2331 : Forces 15 137 10 [1,3,0,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4971⟩, step4972⟩, True.intro⟩, True.intro⟩, step4973⟩, True.intro⟩, step4974⟩, step4975⟩, step4976⟩, step4977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4978 : Forces 15 137 11 [1,3,0,0,0,6,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96940a49c4a4c44f34518828c2),(2,p 0x1d7575ca4a04a4e3cd24418820c2),(2,p 0xeaeaaa4a503491c318818c2)] ?_
  decide +kernel

theorem step4979 : Forces 15 137 11 [1,3,10,0,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195d52529162108)] ?_
  decide +kernel

theorem step4980 : Forces 15 137 11 [1,3,0,10,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step4981 : Forces 15 137 11 [1,3,0,0,10,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step4982 : Forces 15 137 11 [1,3,0,0,0,6,9,8,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step11114 : Forces 15 137 12 [1,3,0,0,0,6,9,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11115 : Forces 15 137 12 [1,3,11,0,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11116 : Forces 15 137 12 [1,3,0,11,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0xeba72d45cb4a0524e292622414834618830c2),(714,p 0xeba62d45ca4a04a4e252622314824418820c2),(238,p 0x75d2d6a2e525025271e314824418820c2),(239,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step11117 : Forces 15 137 12 [1,3,0,0,11,6,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step11118 : Forces 15 137 12 [1,3,0,0,0,6,9,8,11,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step11119 : Forces 15 137 12 [1,3,0,0,0,6,9,8,0,10,11,0,5,2] [] Required := by
  refine priced 10001 [(497,p 0xe9cc58e628b96940a49c524c44f34518828c2),(621,p 0xe9cc58c628b94940949c4a4c44d24418820c2),(124,p 0x3a73165494a04a4e3cb24418820c2),(124,p 0xe6304a523491c318818c2),(63,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step11120 : Forces 15 137 12 [1,3,0,0,0,6,9,8,0,10,0,11,5,2] [] Required := by
  refine priced 20 [(2,p 0x74e5a8b94940a49c4a4c44f2c418820c2),(1,p 0x2d6b2a4a503491c318818c2),(1,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step4983 : Forces 15 137 11 [1,3,0,0,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11115⟩, step11116⟩, step11117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11118⟩, True.intro⟩, step11119⟩, step11120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4984 : Forces 15 137 11 [1,3,0,0,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(1,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(3,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step4985 : Forces 15 137 11 [1,3,0,0,0,6,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2332 : Forces 15 137 10 [1,3,0,0,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4979⟩, step4980⟩, step4981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step4982⟩, step4983⟩, step4984⟩, step4985⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
