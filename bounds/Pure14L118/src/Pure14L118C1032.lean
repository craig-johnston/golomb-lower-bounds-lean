import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22655 : Forces 14 118 10 [3,1,0,0,8,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step22656 : Forces 14 118 10 [3,1,9,0,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344831468a41852082902),(2,p 0x2d6b2689e318c)] ?_
  decide +kernel

theorem step22657 : Forces 14 118 10 [3,1,0,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

theorem step42996 : Forces 14 118 11 [3,1,0,0,8,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step42997 : Forces 14 118 11 [3,1,10,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8daea92730839478c41862083102),(454,p 0x6cd5a8baa990730839468a41852082902),(2273,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step42998 : Forces 14 118 11 [3,1,0,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8daea92730839439c834518828c2),(278,p 0x366ad455344839839ca24418820c2)] ?_
  decide +kernel

theorem step82212 : Forces 14 118 12 [3,1,0,0,8,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step159495 : Forces 14 118 14 [3,1,11,0,8,9,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step159496 : Forces 14 118 14 [3,1,11,13,8,9,10,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173118 : Forces 14 118 15 [3,1,11,0,8,9,10,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173119 : Forces 14 118 15 [3,1,11,14,8,9,10,13,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step173120 : Forces 14 118 15 [3,1,11,0,8,9,10,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step173121 : Forces 14 118 15 [3,1,11,0,8,9,10,13,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159497 : Forces 14 118 14 [3,1,11,0,8,9,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173120⟩, True.intro⟩, step173121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159498 : Forces 14 118 14 [3,1,11,0,8,9,10,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step159499 : Forces 14 118 14 [3,1,11,0,8,9,10,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step130626 : Forces 14 118 13 [3,1,11,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159497⟩, step159498⟩, True.intro⟩, step159499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82213 : Forces 14 118 12 [3,1,11,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130626
  decide +kernel

theorem step82214 : Forces 14 118 12 [3,1,0,11,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step130627 : Forces 14 118 13 [3,1,0,0,8,9,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173122 : Forces 14 118 15 [3,1,12,0,8,9,10,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173123 : Forces 14 118 15 [3,1,12,14,8,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step180436 : Forces 14 118 16 [3,1,12,0,8,9,10,11,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180437 : Forces 14 118 16 [3,1,12,15,8,9,10,11,14,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180438 : Forces 14 118 16 [3,1,12,0,8,9,10,11,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step173124 : Forces 14 118 15 [3,1,12,0,8,9,10,11,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step180436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173125 : Forces 14 118 15 [3,1,12,0,8,9,10,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159500 : Forces 14 118 14 [3,1,12,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173124⟩, True.intro⟩, step173125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130628 : Forces 14 118 13 [3,1,12,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159500
  decide +kernel

theorem step130629 : Forces 14 118 13 [3,1,0,12,8,9,10,11,0,6,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(385,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step159501 : Forces 14 118 14 [3,1,0,0,8,9,10,11,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step159502 : Forces 14 118 14 [3,1,13,0,8,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step159503 : Forces 14 118 14 [3,1,0,13,8,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159504 : Forces 14 118 14 [3,1,0,0,8,9,10,11,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step130630 : Forces 14 118 13 [3,1,0,0,8,9,10,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step159501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159502⟩, step159503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130631 : Forces 14 118 13 [3,1,0,0,8,9,10,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82215 : Forces 14 118 12 [3,1,0,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130628⟩, step130629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130630⟩, True.intro⟩, step130631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82216 : Forces 14 118 12 [3,1,0,0,8,9,10,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step82217 : Forces 14 118 12 [3,1,0,0,8,9,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step42999 : Forces 14 118 11 [3,1,0,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82213⟩, step82214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82215⟩, step82216⟩, True.intro⟩, step82217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82218 : Forces 14 118 12 [3,1,0,0,8,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159505 : Forces 14 118 14 [3,1,11,0,8,9,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159506 : Forces 14 118 14 [3,1,11,13,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173126 : Forces 14 118 15 [3,1,11,0,8,9,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173127 : Forces 14 118 15 [3,1,11,14,8,9,13,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step173128 : Forces 14 118 15 [3,1,11,0,8,9,13,10,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step173129 : Forces 14 118 15 [3,1,11,0,8,9,13,10,0,6,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a52502c420c2104)] ?_
  decide +kernel

theorem step159507 : Forces 14 118 14 [3,1,11,0,8,9,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173128⟩, True.intro⟩, step173129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173130 : Forces 14 118 15 [3,1,11,0,8,9,0,10,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173131 : Forces 14 118 15 [3,1,11,14,8,9,0,10,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step173132 : Forces 14 118 15 [3,1,11,0,8,9,14,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step173133 : Forces 14 118 15 [3,1,11,0,8,9,0,10,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step159508 : Forces 14 118 14 [3,1,11,0,8,9,0,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step173130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173131⟩, True.intro⟩, True.intro⟩, step173132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159509 : Forces 14 118 14 [3,1,11,0,8,9,0,10,0,6,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc2c420c2104)] ?_
  decide +kernel

theorem step130632 : Forces 14 118 13 [3,1,11,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159506⟩, True.intro⟩, True.intro⟩, step159507⟩, True.intro⟩, step159508⟩, True.intro⟩, step159509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82219 : Forces 14 118 12 [3,1,11,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130632
  decide +kernel

theorem step82220 : Forces 14 118 12 [3,1,0,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad46cb4a0a92730839439c834518828c2),(527,p 0x366ad46ca4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step130633 : Forces 14 118 13 [3,1,0,0,8,9,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173134 : Forces 14 118 15 [3,1,12,0,8,9,11,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173135 : Forces 14 118 15 [3,1,12,14,8,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step173136 : Forces 14 118 15 [3,1,12,0,8,9,11,10,14,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step173137 : Forces 14 118 15 [3,1,12,0,8,9,11,10,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159510 : Forces 14 118 14 [3,1,12,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173136⟩, True.intro⟩, step173137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130634 : Forces 14 118 13 [3,1,12,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159510
  decide +kernel

theorem step130635 : Forces 14 118 13 [3,1,0,12,8,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step130636 : Forces 14 118 13 [3,1,0,0,8,9,11,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step130637 : Forces 14 118 13 [3,1,0,0,8,9,11,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step82221 : Forces 14 118 12 [3,1,0,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130634⟩, step130635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130636⟩, True.intro⟩, step130637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82222 : Forces 14 118 12 [3,1,0,0,8,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step82223 : Forces 14 118 12 [3,1,0,0,8,9,0,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step43000 : Forces 14 118 11 [3,1,0,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82219⟩, step82220⟩, True.intro⟩, True.intro⟩, step82221⟩, True.intro⟩, step82222⟩, True.intro⟩, step82223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43001 : Forces 14 118 11 [3,1,0,0,8,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255524e610728d2c518828c2)] ?_
  decide +kernel

theorem step43002 : Forces 14 118 11 [3,1,0,0,8,9,0,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22658 : Forces 14 118 10 [3,1,0,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step42996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42997⟩, step42998⟩, True.intro⟩, True.intro⟩, step42999⟩, step43000⟩, step43001⟩, True.intro⟩, step43002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43003 : Forces 14 118 11 [3,1,0,0,8,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step43004 : Forces 14 118 11 [3,1,10,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daa520e44831478a41852082902),(527,p 0x6cd5a8baa520e44831468a41852082902),(1579,p 0x5ad64c8420318c),(526,p 0x318c)] ?_
  decide +kernel

theorem step43005 : Forces 14 118 11 [3,1,0,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x6cd5a8daa520e4c831441882c518828c2),(566,p 0x6cd5a8daa520e44831439882c518828c2),(189,p 0x6cd5a8baa4a0e44831439882c518820c2),(189,p 0x16b588420318c)] ?_
  decide +kernel

theorem step82224 : Forces 14 118 12 [3,1,0,0,8,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step159511 : Forces 14 118 14 [3,1,11,0,8,10,9,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step159512 : Forces 14 118 14 [3,1,11,13,8,10,9,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173138 : Forces 14 118 15 [3,1,11,0,8,10,9,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173139 : Forces 14 118 15 [3,1,11,14,8,10,9,13,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step173140 : Forces 14 118 15 [3,1,11,0,8,10,9,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step173141 : Forces 14 118 15 [3,1,11,0,8,10,9,13,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159513 : Forces 14 118 14 [3,1,11,0,8,10,9,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173140⟩, True.intro⟩, step173141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159514 : Forces 14 118 14 [3,1,11,0,8,10,9,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step159515 : Forces 14 118 14 [3,1,11,0,8,10,9,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step130638 : Forces 14 118 13 [3,1,11,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159513⟩, step159514⟩, True.intro⟩, step159515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82225 : Forces 14 118 12 [3,1,11,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130638
  decide +kernel

theorem step82226 : Forces 14 118 12 [3,1,0,11,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step130639 : Forces 14 118 13 [3,1,0,0,8,10,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173142 : Forces 14 118 15 [3,1,12,0,8,10,9,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173143 : Forces 14 118 15 [3,1,12,14,8,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step173144 : Forces 14 118 15 [3,1,12,0,8,10,9,11,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step173145 : Forces 14 118 15 [3,1,12,0,8,10,9,11,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159516 : Forces 14 118 14 [3,1,12,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173144⟩, True.intro⟩, step173145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130640 : Forces 14 118 13 [3,1,12,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159516
  decide +kernel

theorem step130641 : Forces 14 118 13 [3,1,0,12,8,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130642 : Forces 14 118 13 [3,1,0,0,8,10,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step130643 : Forces 14 118 13 [3,1,0,0,8,10,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82227 : Forces 14 118 12 [3,1,0,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130640⟩, step130641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130642⟩, True.intro⟩, step130643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82228 : Forces 14 118 12 [3,1,0,0,8,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250610828d2c518828c2)] ?_
  decide +kernel

theorem step82229 : Forces 14 118 12 [3,1,0,0,8,10,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step43006 : Forces 14 118 11 [3,1,0,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82225⟩, step82226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82227⟩, step82228⟩, True.intro⟩, step82229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82230 : Forces 14 118 12 [3,1,0,0,8,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step82231 : Forces 14 118 12 [3,1,11,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step82232 : Forces 14 118 12 [3,1,0,11,8,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step82233 : Forces 14 118 12 [3,1,0,0,8,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82234 : Forces 14 118 12 [3,1,0,0,8,0,9,10,11,6,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step82235 : Forces 14 118 12 [3,1,0,0,8,0,9,10,0,6,11,5,2] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c990628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(278,p 0x5494a078e628b1c318818c2),(556,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step43007 : Forces 14 118 11 [3,1,0,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82231⟩, step82232⟩, True.intro⟩, step82233⟩, True.intro⟩, True.intro⟩, step82234⟩, True.intro⟩, step82235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43008 : Forces 14 118 11 [3,1,0,0,8,0,9,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step43009 : Forces 14 118 11 [3,1,0,0,8,0,9,0,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22659 : Forces 14 118 10 [3,1,0,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43004⟩, step43005⟩, True.intro⟩, step43006⟩, True.intro⟩, step43007⟩, step43008⟩, True.intro⟩, step43009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43010 : Forces 14 118 11 [3,1,0,0,8,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step43011 : Forces 14 118 11 [3,1,10,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x6cd5a8d96941544831468c41852082902),(714,p 0x6cd5a8b94941344831468a41852082902),(1429,p 0x5ad625291e318c),(714,p 0x25291e318c)] ?_
  decide +kernel

theorem step43012 : Forces 14 118 11 [3,1,0,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8d9894154c8314418834618828c2),(1,p 0x6cd5a8d9694154c831439882c518828c2),(1,p 0x6cd5a8b94941344831431882c518820c2),(1,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step82236 : Forces 14 118 12 [3,1,0,0,8,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159517 : Forces 14 118 14 [3,1,11,0,8,10,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159518 : Forces 14 118 14 [3,1,11,13,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173146 : Forces 14 118 15 [3,1,11,0,8,10,13,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173147 : Forces 14 118 15 [3,1,11,14,8,10,13,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step173148 : Forces 14 118 15 [3,1,11,0,8,10,13,9,14,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step173149 : Forces 14 118 15 [3,1,11,0,8,10,13,9,0,6,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a52502c420c2104)] ?_
  decide +kernel

theorem step159519 : Forces 14 118 14 [3,1,11,0,8,10,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173148⟩, True.intro⟩, step173149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173150 : Forces 14 118 15 [3,1,11,0,8,10,0,9,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173151 : Forces 14 118 15 [3,1,11,14,8,10,0,9,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step184778 : Forces 14 118 17 [3,1,11,0,8,10,14,9,13,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184779 : Forces 14 118 17 [3,1,11,16,8,10,14,9,13,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step184780 : Forces 14 118 17 [3,1,11,0,8,10,14,9,13,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step180439 : Forces 14 118 16 [3,1,11,0,8,10,14,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step184778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173152 : Forces 14 118 15 [3,1,11,0,8,10,14,9,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180439
  decide +kernel

theorem step173153 : Forces 14 118 15 [3,1,11,0,8,10,0,9,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step159520 : Forces 14 118 14 [3,1,11,0,8,10,0,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step173150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173151⟩, True.intro⟩, True.intro⟩, step173152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159521 : Forces 14 118 14 [3,1,11,0,8,10,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step130644 : Forces 14 118 13 [3,1,11,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159518⟩, True.intro⟩, True.intro⟩, step159519⟩, True.intro⟩, step159520⟩, True.intro⟩, step159521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82237 : Forces 14 118 12 [3,1,11,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130644
  decide +kernel

theorem step82238 : Forces 14 118 12 [3,1,0,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c834518828c2),(385,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step130645 : Forces 14 118 13 [3,1,0,0,8,10,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173154 : Forces 14 118 15 [3,1,12,0,8,10,11,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173155 : Forces 14 118 15 [3,1,12,14,8,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step173156 : Forces 14 118 15 [3,1,12,0,8,10,11,9,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step173157 : Forces 14 118 15 [3,1,12,0,8,10,11,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step159522 : Forces 14 118 14 [3,1,12,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173156⟩, True.intro⟩, step173157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130646 : Forces 14 118 13 [3,1,12,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159522
  decide +kernel

theorem step130647 : Forces 14 118 13 [3,1,0,12,8,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130648 : Forces 14 118 13 [3,1,0,0,8,10,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step130649 : Forces 14 118 13 [3,1,0,0,8,10,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step82239 : Forces 14 118 12 [3,1,0,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130646⟩, step130647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130648⟩, True.intro⟩, step130649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82240 : Forces 14 118 12 [3,1,0,0,8,10,0,9,11,6,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step82241 : Forces 14 118 12 [3,1,0,0,8,10,0,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step43013 : Forces 14 118 11 [3,1,0,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82237⟩, step82238⟩, True.intro⟩, True.intro⟩, step82239⟩, True.intro⟩, step82240⟩, True.intro⟩, step82241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82242 : Forces 14 118 12 [3,1,0,0,8,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step82243 : Forces 14 118 12 [3,1,11,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step82244 : Forces 14 118 12 [3,1,0,11,8,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step82245 : Forces 14 118 12 [3,1,0,0,8,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82246 : Forces 14 118 12 [3,1,0,0,8,0,10,9,11,6,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step82247 : Forces 14 118 12 [3,1,0,0,8,0,10,9,0,6,11,5,2] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c990628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(278,p 0x5494a078e628b1c318818c2),(556,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step43014 : Forces 14 118 11 [3,1,0,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82243⟩, step82244⟩, True.intro⟩, step82245⟩, True.intro⟩, True.intro⟩, step82246⟩, True.intro⟩, step82247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43015 : Forces 14 118 11 [3,1,0,0,8,0,0,9,10,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step43016 : Forces 14 118 11 [3,1,0,0,8,0,0,9,0,6,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b2d282a890628f2c518828c2),(476,p 0x1729282288e628d24418820c2),(953,p 0x1525282278c628b1c318818c2),(476,p 0x3c63182108)] ?_
  decide +kernel

theorem step22660 : Forces 14 118 10 [3,1,0,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43011⟩, step43012⟩, True.intro⟩, step43013⟩, step43014⟩, True.intro⟩, step43015⟩, True.intro⟩, step43016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22661 : Forces 14 118 10 [3,1,0,0,8,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4aaa990628d2c518828c2)] ?_
  decide +kernel

theorem step22662 : Forces 14 118 10 [3,1,0,0,8,0,0,0,0,6,9,5,2] [] Required := by
  refine priced 10000 [(500,p 0x36baa990628f34518828c2),(167,p 0x36aa6890628f2c518828c2),(166,p 0x32aa688e628d2c518828c2),(667,p 0x2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step12170 : Forces 14 118 9 [3,1,0,0,8,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step22655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22656⟩, step22657⟩, True.intro⟩, step22658⟩, step22659⟩, step22660⟩, step22661⟩, True.intro⟩, step22662⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
