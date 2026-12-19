import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60749 : Forces 13 101 10 [1,5,0,0,0,0,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step60750 : Forces 13 101 10 [1,5,9,0,0,0,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step113366 : Forces 13 101 11 [1,5,0,9,0,0,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step113367 : Forces 13 101 11 [1,5,10,9,0,0,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step181097 : Forces 13 101 12 [1,5,0,9,10,0,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step181098 : Forces 13 101 12 [1,5,11,9,10,0,0,2,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step358429 : Forces 13 101 14 [1,5,0,9,10,11,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358430 : Forces 13 101 14 [1,5,13,9,10,11,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step358431 : Forces 13 101 14 [1,5,0,9,10,11,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358432 : Forces 13 101 14 [1,5,0,9,10,11,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269000 : Forces 13 101 13 [1,5,0,9,10,11,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358431⟩, True.intro⟩, step358432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181099 : Forces 13 101 12 [1,5,0,9,10,11,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269000
  decide +kernel

theorem step408614 : Forces 13 101 15 [1,5,0,9,10,0,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408615 : Forces 13 101 15 [1,5,14,9,10,0,11,2,0,8,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step445145 : Forces 13 101 17 [1,5,0,9,10,14,11,2,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445146 : Forces 13 101 17 [1,5,16,9,10,14,11,2,0,8,4,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step445147 : Forces 13 101 17 [1,5,0,9,10,14,11,2,16,8,4,3] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step434092 : Forces 13 101 16 [1,5,0,9,10,14,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step445145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408616 : Forces 13 101 15 [1,5,0,9,10,14,11,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434092
  decide +kernel

theorem step408617 : Forces 13 101 15 [1,5,0,9,10,0,11,2,14,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step358433 : Forces 13 101 14 [1,5,0,9,10,0,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408615⟩, True.intro⟩, True.intro⟩, step408616⟩, True.intro⟩, True.intro⟩, step408617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269001 : Forces 13 101 13 [1,5,0,9,10,0,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358433
  decide +kernel

theorem step181100 : Forces 13 101 12 [1,5,0,9,10,0,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269001
  decide +kernel

theorem step181101 : Forces 13 101 12 [1,5,0,9,10,0,0,2,11,8,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step113368 : Forces 13 101 11 [1,5,0,9,10,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181098⟩, True.intro⟩, True.intro⟩, step181099⟩, step181100⟩, True.intro⟩, step181101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181102 : Forces 13 101 12 [1,5,0,9,0,10,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358434 : Forces 13 101 14 [1,5,11,9,0,10,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step408618 : Forces 13 101 15 [1,5,11,9,13,10,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408619 : Forces 13 101 15 [1,5,11,9,13,10,14,2,0,8,4,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step408620 : Forces 13 101 15 [1,5,11,9,13,10,0,2,14,8,4,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step358435 : Forces 13 101 14 [1,5,11,9,13,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408619⟩, True.intro⟩, step408620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358436 : Forces 13 101 14 [1,5,11,9,0,10,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358437 : Forces 13 101 14 [1,5,11,9,0,10,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269002 : Forces 13 101 13 [1,5,11,9,0,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358435⟩, True.intro⟩, step358436⟩, True.intro⟩, step358437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181103 : Forces 13 101 12 [1,5,11,9,0,10,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269002
  decide +kernel

theorem step358438 : Forces 13 101 14 [1,5,0,9,11,10,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408621 : Forces 13 101 15 [1,5,13,9,11,10,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449394 : Forces 13 101 18 [1,5,13,9,11,10,14,2,0,8,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449395 : Forces 13 101 18 [1,5,13,9,11,10,14,2,17,8,4,3] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step445148 : Forces 13 101 17 [1,5,13,9,11,10,14,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step449394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434093 : Forces 13 101 16 [1,5,13,9,11,10,14,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step445148
  decide +kernel

theorem step408622 : Forces 13 101 15 [1,5,13,9,11,10,14,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434093
  decide +kernel

theorem step408623 : Forces 13 101 15 [1,5,13,9,11,10,0,2,14,8,4,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step358439 : Forces 13 101 14 [1,5,13,9,11,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408622⟩, True.intro⟩, step408623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358440 : Forces 13 101 14 [1,5,0,9,11,10,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358441 : Forces 13 101 14 [1,5,0,9,11,10,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269003 : Forces 13 101 13 [1,5,0,9,11,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358440⟩, True.intro⟩, step358441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181104 : Forces 13 101 12 [1,5,0,9,11,10,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269003
  decide +kernel

theorem step408624 : Forces 13 101 15 [1,5,0,9,0,10,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408625 : Forces 13 101 15 [1,5,14,9,0,10,11,2,0,8,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step408626 : Forces 13 101 15 [1,5,0,9,14,10,11,2,0,8,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step408627 : Forces 13 101 15 [1,5,0,9,0,10,11,2,14,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step358442 : Forces 13 101 14 [1,5,0,9,0,10,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408625⟩, True.intro⟩, step408626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269004 : Forces 13 101 13 [1,5,0,9,0,10,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358442
  decide +kernel

theorem step181105 : Forces 13 101 12 [1,5,0,9,0,10,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269004
  decide +kernel

theorem step181106 : Forces 13 101 12 [1,5,0,9,0,10,0,2,11,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113369 : Forces 13 101 11 [1,5,0,9,0,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181103⟩, True.intro⟩, step181104⟩, True.intro⟩, step181105⟩, True.intro⟩, step181106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113370 : Forces 13 101 11 [1,5,0,9,0,0,10,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113371 : Forces 13 101 11 [1,5,0,9,0,0,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60751 : Forces 13 101 10 [1,5,0,9,0,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113367⟩, True.intro⟩, step113368⟩, step113369⟩, step113370⟩, True.intro⟩, step113371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113372 : Forces 13 101 11 [1,5,0,0,9,0,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step113373 : Forces 13 101 11 [1,5,10,0,9,0,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step181107 : Forces 13 101 12 [1,5,0,10,9,0,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step181108 : Forces 13 101 12 [1,5,11,10,9,0,0,2,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step358443 : Forces 13 101 14 [1,5,0,10,9,11,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358444 : Forces 13 101 14 [1,5,13,10,9,11,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step358445 : Forces 13 101 14 [1,5,0,10,9,11,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358446 : Forces 13 101 14 [1,5,0,10,9,11,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269005 : Forces 13 101 13 [1,5,0,10,9,11,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358445⟩, True.intro⟩, step358446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181109 : Forces 13 101 12 [1,5,0,10,9,11,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269005
  decide +kernel

theorem step408628 : Forces 13 101 15 [1,5,0,10,9,0,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408629 : Forces 13 101 15 [1,5,14,10,9,0,11,2,0,8,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step445149 : Forces 13 101 17 [1,5,0,10,9,14,11,2,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449396 : Forces 13 101 18 [1,5,16,10,9,14,11,2,0,8,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449397 : Forces 13 101 18 [1,5,16,10,9,14,11,2,17,8,4,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step445150 : Forces 13 101 17 [1,5,16,10,9,14,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step449396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445151 : Forces 13 101 17 [1,5,0,10,9,14,11,2,16,8,4,3] [] Required := by
  refine collision 3 6 7 12 33 ?_
  decide +kernel

theorem step434094 : Forces 13 101 16 [1,5,0,10,9,14,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step445149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408630 : Forces 13 101 15 [1,5,0,10,9,14,11,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434094
  decide +kernel

theorem step408631 : Forces 13 101 15 [1,5,0,10,9,0,11,2,14,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step358447 : Forces 13 101 14 [1,5,0,10,9,0,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408629⟩, True.intro⟩, True.intro⟩, step408630⟩, True.intro⟩, True.intro⟩, step408631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269006 : Forces 13 101 13 [1,5,0,10,9,0,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358447
  decide +kernel

theorem step181110 : Forces 13 101 12 [1,5,0,10,9,0,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269006
  decide +kernel

theorem step181111 : Forces 13 101 12 [1,5,0,10,9,0,0,2,11,8,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step113374 : Forces 13 101 11 [1,5,0,10,9,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181108⟩, True.intro⟩, True.intro⟩, step181109⟩, step181110⟩, True.intro⟩, step181111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181112 : Forces 13 101 12 [1,5,0,0,9,10,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step181113 : Forces 13 101 12 [1,5,11,0,9,10,0,2,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step358448 : Forces 13 101 14 [1,5,0,11,9,10,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358449 : Forces 13 101 14 [1,5,13,11,9,10,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358450 : Forces 13 101 14 [1,5,0,11,9,10,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358451 : Forces 13 101 14 [1,5,0,11,9,10,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269007 : Forces 13 101 13 [1,5,0,11,9,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358450⟩, True.intro⟩, step358451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181114 : Forces 13 101 12 [1,5,0,11,9,10,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269007
  decide +kernel

theorem step408632 : Forces 13 101 15 [1,5,0,0,9,10,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step408633 : Forces 13 101 15 [1,5,14,0,9,10,11,2,0,8,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step408634 : Forces 13 101 15 [1,5,0,14,9,10,11,2,0,8,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step408635 : Forces 13 101 15 [1,5,0,0,9,10,11,2,14,8,4,3] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step358452 : Forces 13 101 14 [1,5,0,0,9,10,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408633⟩, step408634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269008 : Forces 13 101 13 [1,5,0,0,9,10,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358452
  decide +kernel

theorem step181115 : Forces 13 101 12 [1,5,0,0,9,10,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269008
  decide +kernel

theorem step181116 : Forces 13 101 12 [1,5,0,0,9,10,0,2,11,8,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step113375 : Forces 13 101 11 [1,5,0,0,9,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181113⟩, step181114⟩, True.intro⟩, True.intro⟩, step181115⟩, True.intro⟩, step181116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113376 : Forces 13 101 11 [1,5,0,0,9,0,10,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113377 : Forces 13 101 11 [1,5,0,0,9,0,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60752 : Forces 13 101 10 [1,5,0,0,9,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113373⟩, step113374⟩, True.intro⟩, step113375⟩, step113376⟩, True.intro⟩, step113377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113378 : Forces 13 101 11 [1,5,0,0,0,9,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113379 : Forces 13 101 11 [1,5,10,0,0,9,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step181117 : Forces 13 101 12 [1,5,0,10,0,9,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358453 : Forces 13 101 14 [1,5,11,10,0,9,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step408636 : Forces 13 101 15 [1,5,11,10,13,9,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408637 : Forces 13 101 15 [1,5,11,10,13,9,14,2,0,8,4,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step408638 : Forces 13 101 15 [1,5,11,10,13,9,0,2,14,8,4,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step358454 : Forces 13 101 14 [1,5,11,10,13,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408637⟩, True.intro⟩, step408638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358455 : Forces 13 101 14 [1,5,11,10,0,9,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358456 : Forces 13 101 14 [1,5,11,10,0,9,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269009 : Forces 13 101 13 [1,5,11,10,0,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358454⟩, True.intro⟩, step358455⟩, True.intro⟩, step358456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181118 : Forces 13 101 12 [1,5,11,10,0,9,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269009
  decide +kernel

theorem step358457 : Forces 13 101 14 [1,5,0,10,11,9,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408639 : Forces 13 101 15 [1,5,13,10,11,9,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408640 : Forces 13 101 15 [1,5,13,10,11,9,14,2,0,8,4,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step408641 : Forces 13 101 15 [1,5,13,10,11,9,0,2,14,8,4,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step358458 : Forces 13 101 14 [1,5,13,10,11,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408640⟩, True.intro⟩, step408641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358459 : Forces 13 101 14 [1,5,0,10,11,9,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358460 : Forces 13 101 14 [1,5,0,10,11,9,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269010 : Forces 13 101 13 [1,5,0,10,11,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358459⟩, True.intro⟩, step358460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181119 : Forces 13 101 12 [1,5,0,10,11,9,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269010
  decide +kernel

theorem step408642 : Forces 13 101 15 [1,5,0,10,0,9,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408643 : Forces 13 101 15 [1,5,14,10,0,9,11,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step445152 : Forces 13 101 17 [1,5,0,10,14,9,11,2,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445153 : Forces 13 101 17 [1,5,16,10,14,9,11,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step445154 : Forces 13 101 17 [1,5,0,10,14,9,11,2,16,8,4,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step434095 : Forces 13 101 16 [1,5,0,10,14,9,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step445152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408644 : Forces 13 101 15 [1,5,0,10,14,9,11,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434095
  decide +kernel

theorem step408645 : Forces 13 101 15 [1,5,0,10,0,9,11,2,14,8,4,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step358461 : Forces 13 101 14 [1,5,0,10,0,9,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408643⟩, True.intro⟩, step408644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269011 : Forces 13 101 13 [1,5,0,10,0,9,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358461
  decide +kernel

theorem step181120 : Forces 13 101 12 [1,5,0,10,0,9,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269011
  decide +kernel

theorem step181121 : Forces 13 101 12 [1,5,0,10,0,9,0,2,11,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113380 : Forces 13 101 11 [1,5,0,10,0,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181118⟩, True.intro⟩, step181119⟩, True.intro⟩, step181120⟩, True.intro⟩, step181121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181122 : Forces 13 101 12 [1,5,0,0,10,9,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step181123 : Forces 13 101 12 [1,5,11,0,10,9,0,2,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x992940839c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step358462 : Forces 13 101 14 [1,5,0,11,10,9,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358463 : Forces 13 101 14 [1,5,13,11,10,9,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358464 : Forces 13 101 14 [1,5,0,11,10,9,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358465 : Forces 13 101 14 [1,5,0,11,10,9,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269012 : Forces 13 101 13 [1,5,0,11,10,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358464⟩, True.intro⟩, step358465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181124 : Forces 13 101 12 [1,5,0,11,10,9,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269012
  decide +kernel

theorem step408646 : Forces 13 101 15 [1,5,0,0,10,9,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step408647 : Forces 13 101 15 [1,5,14,0,10,9,11,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step445155 : Forces 13 101 17 [1,5,0,14,10,9,11,2,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445156 : Forces 13 101 17 [1,5,16,14,10,9,11,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step445157 : Forces 13 101 17 [1,5,0,14,10,9,11,2,16,8,4,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step434096 : Forces 13 101 16 [1,5,0,14,10,9,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step445155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408648 : Forces 13 101 15 [1,5,0,14,10,9,11,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434096
  decide +kernel

theorem step408649 : Forces 13 101 15 [1,5,0,0,10,9,11,2,14,8,4,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step358466 : Forces 13 101 14 [1,5,0,0,10,9,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408647⟩, step408648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269013 : Forces 13 101 13 [1,5,0,0,10,9,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358466
  decide +kernel

theorem step181125 : Forces 13 101 12 [1,5,0,0,10,9,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269013
  decide +kernel

theorem step181126 : Forces 13 101 12 [1,5,0,0,10,9,0,2,11,8,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step113381 : Forces 13 101 11 [1,5,0,0,10,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181123⟩, step181124⟩, True.intro⟩, True.intro⟩, step181125⟩, True.intro⟩, step181126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113382 : Forces 13 101 11 [1,5,0,0,0,9,10,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113383 : Forces 13 101 11 [1,5,0,0,0,9,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60753 : Forces 13 101 10 [1,5,0,0,0,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113379⟩, step113380⟩, step113381⟩, True.intro⟩, step113382⟩, True.intro⟩, step113383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60754 : Forces 13 101 10 [1,5,0,0,0,0,9,2,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step60755 : Forces 13 101 10 [1,5,0,0,0,0,0,2,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step28343 : Forces 13 101 9 [1,5,0,0,0,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60750⟩, step60751⟩, step60752⟩, step60753⟩, step60754⟩, True.intro⟩, step60755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
