import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step74463 : Forces 13 101 10 [1,4,0,3,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step74464 : Forces 13 101 10 [1,4,9,3,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step134310 : Forces 13 101 11 [1,4,0,3,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step134311 : Forces 13 101 11 [1,4,10,3,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134312 : Forces 13 101 11 [1,4,0,3,9,10,0,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0xcaa890730739439c82c518828c2),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step134313 : Forces 13 101 11 [1,4,0,3,9,0,10,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step210570 : Forces 13 101 12 [1,4,0,3,9,0,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step210571 : Forces 13 101 12 [1,4,11,3,9,0,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210572 : Forces 13 101 12 [1,4,0,3,9,11,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x64a4a0890730739439c82c518828c2),(3,p 0x94a439ce)] ?_
  decide +kernel

theorem step418164 : Forces 13 101 15 [1,4,0,3,9,0,11,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418165 : Forces 13 101 15 [1,4,14,3,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step446620 : Forces 13 101 17 [1,4,0,3,9,14,11,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446621 : Forces 13 101 17 [1,4,16,3,9,14,11,10,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step446622 : Forces 13 101 17 [1,4,0,3,9,14,11,10,16,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step438464 : Forces 13 101 16 [1,4,0,3,9,14,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step446620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418166 : Forces 13 101 15 [1,4,0,3,9,14,11,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step438464
  decide +kernel

theorem step418167 : Forces 13 101 15 [1,4,0,3,9,0,11,10,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step376945 : Forces 13 101 14 [1,4,0,3,9,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step418164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418165⟩, True.intro⟩, True.intro⟩, step418166⟩, True.intro⟩, True.intro⟩, step418167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303102 : Forces 13 101 13 [1,4,0,3,9,0,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376945
  decide +kernel

theorem step210573 : Forces 13 101 12 [1,4,0,3,9,0,11,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step303102
  decide +kernel

theorem step210574 : Forces 13 101 12 [1,4,0,3,9,0,0,10,11,7,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x113c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step134314 : Forces 13 101 11 [1,4,0,3,9,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step210570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210571⟩, True.intro⟩, True.intro⟩, step210572⟩, step210573⟩, True.intro⟩, step210574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134315 : Forces 13 101 11 [1,4,0,3,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x5513c6314318824418820c2),(3333,p 0x89e318c)] ?_
  decide +kernel

theorem step74465 : Forces 13 101 10 [1,4,0,3,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step134310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134311⟩, True.intro⟩, True.intro⟩, step134312⟩, step134313⟩, step134314⟩, step134315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134316 : Forces 13 101 11 [1,4,0,3,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134317 : Forces 13 101 11 [1,4,10,3,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134318 : Forces 13 101 11 [1,4,0,3,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210575 : Forces 13 101 12 [1,4,0,3,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210576 : Forces 13 101 12 [1,4,11,3,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303103 : Forces 13 101 13 [1,4,0,3,11,9,10,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step303104 : Forces 13 101 13 [1,4,12,3,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446623 : Forces 13 101 17 [1,4,0,3,11,9,10,12,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446624 : Forces 13 101 17 [1,4,16,3,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step446625 : Forces 13 101 17 [1,4,0,3,11,9,10,12,16,7,6,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step438465 : Forces 13 101 16 [1,4,0,3,11,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step446623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418168 : Forces 13 101 15 [1,4,0,3,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step438465
  decide +kernel

theorem step376946 : Forces 13 101 14 [1,4,0,3,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step418168
  decide +kernel

theorem step303105 : Forces 13 101 13 [1,4,0,3,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376946
  decide +kernel

theorem step303106 : Forces 13 101 13 [1,4,0,3,11,9,10,0,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210577 : Forces 13 101 12 [1,4,0,3,11,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step303103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303105⟩, step303106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303107 : Forces 13 101 13 [1,4,0,3,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303108 : Forces 13 101 13 [1,4,12,3,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303109 : Forces 13 101 13 [1,4,0,3,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303110 : Forces 13 101 13 [1,4,0,3,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210578 : Forces 13 101 12 [1,4,0,3,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step303107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303108⟩, True.intro⟩, step303109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303111 : Forces 13 101 13 [1,4,0,3,0,9,10,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303112 : Forces 13 101 13 [1,4,12,3,0,9,10,0,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303113 : Forces 13 101 13 [1,4,0,3,12,9,10,0,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418169 : Forces 13 101 15 [1,4,0,3,0,9,10,12,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418170 : Forces 13 101 15 [1,4,14,3,0,9,10,12,11,7,6,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418171 : Forces 13 101 15 [1,4,0,3,14,9,10,12,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step376947 : Forces 13 101 14 [1,4,0,3,0,9,10,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step418169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418170⟩, True.intro⟩, step418171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303114 : Forces 13 101 13 [1,4,0,3,0,9,10,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376947
  decide +kernel

theorem step210579 : Forces 13 101 12 [1,4,0,3,0,9,10,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step303111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303112⟩, True.intro⟩, step303113⟩, True.intro⟩, True.intro⟩, step303114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134319 : Forces 13 101 11 [1,4,0,3,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step210575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210576⟩, True.intro⟩, step210577⟩, True.intro⟩, True.intro⟩, step210578⟩, step210579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210580 : Forces 13 101 12 [1,4,0,3,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210581 : Forces 13 101 12 [1,4,11,3,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303115 : Forces 13 101 13 [1,4,0,3,11,9,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303116 : Forces 13 101 13 [1,4,12,3,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446626 : Forces 13 101 17 [1,4,0,3,11,9,12,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446627 : Forces 13 101 17 [1,4,16,3,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step446628 : Forces 13 101 17 [1,4,0,3,11,9,12,10,16,7,6,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step438466 : Forces 13 101 16 [1,4,0,3,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step446626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418172 : Forces 13 101 15 [1,4,0,3,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step438466
  decide +kernel

theorem step376948 : Forces 13 101 14 [1,4,0,3,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step418172
  decide +kernel

theorem step303117 : Forces 13 101 13 [1,4,0,3,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376948
  decide +kernel

theorem step303118 : Forces 13 101 13 [1,4,0,3,11,9,0,10,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step210582 : Forces 13 101 12 [1,4,0,3,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step303115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303117⟩, True.intro⟩, step303118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303119 : Forces 13 101 13 [1,4,0,3,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303120 : Forces 13 101 13 [1,4,12,3,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303121 : Forces 13 101 13 [1,4,0,3,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418173 : Forces 13 101 15 [1,4,0,3,0,9,11,10,12,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418174 : Forces 13 101 15 [1,4,14,3,0,9,11,10,12,7,6,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step418175 : Forces 13 101 15 [1,4,0,3,14,9,11,10,12,7,6,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step376949 : Forces 13 101 14 [1,4,0,3,0,9,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step418173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418174⟩, True.intro⟩, step418175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303122 : Forces 13 101 13 [1,4,0,3,0,9,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376949
  decide +kernel

theorem step210583 : Forces 13 101 12 [1,4,0,3,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step303119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303120⟩, True.intro⟩, step303121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303123 : Forces 13 101 13 [1,4,0,3,0,9,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303124 : Forces 13 101 13 [1,4,12,3,0,9,0,10,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303125 : Forces 13 101 13 [1,4,0,3,12,9,0,10,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303126 : Forces 13 101 13 [1,4,0,3,0,9,12,10,11,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step210584 : Forces 13 101 12 [1,4,0,3,0,9,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step303123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303124⟩, True.intro⟩, step303125⟩, True.intro⟩, step303126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134320 : Forces 13 101 11 [1,4,0,3,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step210580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210581⟩, True.intro⟩, step210582⟩, True.intro⟩, step210583⟩, True.intro⟩, step210584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210585 : Forces 13 101 12 [1,4,0,3,0,9,0,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210586 : Forces 13 101 12 [1,4,11,3,0,9,0,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210587 : Forces 13 101 12 [1,4,0,3,11,9,0,0,10,7,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step303127 : Forces 13 101 13 [1,4,0,3,0,9,11,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303128 : Forces 13 101 13 [1,4,12,3,0,9,11,0,10,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303129 : Forces 13 101 13 [1,4,0,3,12,9,11,0,10,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303130 : Forces 13 101 13 [1,4,0,3,0,9,11,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210588 : Forces 13 101 12 [1,4,0,3,0,9,11,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step303127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303128⟩, True.intro⟩, step303129⟩, True.intro⟩, True.intro⟩, step303130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303131 : Forces 13 101 13 [1,4,0,3,0,9,0,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303132 : Forces 13 101 13 [1,4,12,3,0,9,0,11,10,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303133 : Forces 13 101 13 [1,4,0,3,12,9,0,11,10,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303134 : Forces 13 101 13 [1,4,0,3,0,9,12,11,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210589 : Forces 13 101 12 [1,4,0,3,0,9,0,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step303131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303132⟩, True.intro⟩, step303133⟩, True.intro⟩, step303134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134321 : Forces 13 101 11 [1,4,0,3,0,9,0,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step210585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210586⟩, True.intro⟩, step210587⟩, True.intro⟩, step210588⟩, step210589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74466 : Forces 13 101 10 [1,4,0,3,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step134316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134317⟩, True.intro⟩, step134318⟩, True.intro⟩, step134319⟩, step134320⟩, step134321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134322 : Forces 13 101 11 [1,4,0,3,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134323 : Forces 13 101 11 [1,4,10,3,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134324 : Forces 13 101 11 [1,4,0,3,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210590 : Forces 13 101 12 [1,4,0,3,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210591 : Forces 13 101 12 [1,4,11,3,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303135 : Forces 13 101 13 [1,4,0,3,11,10,9,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step303136 : Forces 13 101 13 [1,4,12,3,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303137 : Forces 13 101 13 [1,4,0,3,11,10,9,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step303138 : Forces 13 101 13 [1,4,0,3,11,10,9,0,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210592 : Forces 13 101 12 [1,4,0,3,11,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step303135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303137⟩, step303138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303139 : Forces 13 101 13 [1,4,0,3,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303140 : Forces 13 101 13 [1,4,12,3,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303141 : Forces 13 101 13 [1,4,0,3,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303142 : Forces 13 101 13 [1,4,0,3,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210593 : Forces 13 101 12 [1,4,0,3,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step303139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303140⟩, True.intro⟩, step303141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303143 : Forces 13 101 13 [1,4,0,3,0,10,9,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303144 : Forces 13 101 13 [1,4,12,3,0,10,9,0,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303145 : Forces 13 101 13 [1,4,0,3,12,10,9,0,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418176 : Forces 13 101 15 [1,4,0,3,0,10,9,12,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418177 : Forces 13 101 15 [1,4,14,3,0,10,9,12,11,7,6,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418178 : Forces 13 101 15 [1,4,0,3,14,10,9,12,11,7,6,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step376950 : Forces 13 101 14 [1,4,0,3,0,10,9,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step418176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418177⟩, True.intro⟩, step418178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303146 : Forces 13 101 13 [1,4,0,3,0,10,9,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376950
  decide +kernel

theorem step210594 : Forces 13 101 12 [1,4,0,3,0,10,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step303143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303144⟩, True.intro⟩, step303145⟩, True.intro⟩, True.intro⟩, step303146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134325 : Forces 13 101 11 [1,4,0,3,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step210590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210591⟩, True.intro⟩, step210592⟩, True.intro⟩, True.intro⟩, step210593⟩, step210594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210595 : Forces 13 101 12 [1,4,0,3,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210596 : Forces 13 101 12 [1,4,11,3,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303147 : Forces 13 101 13 [1,4,0,3,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step303148 : Forces 13 101 13 [1,4,12,3,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446629 : Forces 13 101 17 [1,4,0,3,11,12,9,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446630 : Forces 13 101 17 [1,4,16,3,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446631 : Forces 13 101 17 [1,4,0,3,11,12,9,10,16,7,6,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step438467 : Forces 13 101 16 [1,4,0,3,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step446629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418179 : Forces 13 101 15 [1,4,0,3,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step438467
  decide +kernel

theorem step376951 : Forces 13 101 14 [1,4,0,3,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step418179
  decide +kernel

theorem step303149 : Forces 13 101 13 [1,4,0,3,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376951
  decide +kernel

theorem step303150 : Forces 13 101 13 [1,4,0,3,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210597 : Forces 13 101 12 [1,4,0,3,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step303147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303148⟩, True.intro⟩, True.intro⟩, step303149⟩, True.intro⟩, True.intro⟩, step303150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303151 : Forces 13 101 13 [1,4,0,3,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303152 : Forces 13 101 13 [1,4,12,3,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303153 : Forces 13 101 13 [1,4,0,3,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303154 : Forces 13 101 13 [1,4,0,3,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210598 : Forces 13 101 12 [1,4,0,3,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step303151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303152⟩, True.intro⟩, step303153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303155 : Forces 13 101 13 [1,4,0,3,0,0,9,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step303156 : Forces 13 101 13 [1,4,12,3,0,0,9,10,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303157 : Forces 13 101 13 [1,4,0,3,12,0,9,10,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303158 : Forces 13 101 13 [1,4,0,3,0,12,9,10,11,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step210599 : Forces 13 101 12 [1,4,0,3,0,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step303155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303156⟩, True.intro⟩, step303157⟩, step303158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134326 : Forces 13 101 11 [1,4,0,3,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step210595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210596⟩, True.intro⟩, step210597⟩, step210598⟩, True.intro⟩, True.intro⟩, step210599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210600 : Forces 13 101 12 [1,4,0,3,0,0,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210601 : Forces 13 101 12 [1,4,11,3,0,0,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303159 : Forces 13 101 13 [1,4,0,3,11,0,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303160 : Forces 13 101 13 [1,4,12,3,11,0,9,0,10,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303161 : Forces 13 101 13 [1,4,0,3,11,12,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step303162 : Forces 13 101 13 [1,4,0,3,11,0,9,12,10,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step210602 : Forces 13 101 12 [1,4,0,3,11,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step303159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303160⟩, True.intro⟩, True.intro⟩, step303161⟩, True.intro⟩, step303162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303163 : Forces 13 101 13 [1,4,0,3,0,11,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303164 : Forces 13 101 13 [1,4,12,3,0,11,9,0,10,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303165 : Forces 13 101 13 [1,4,0,3,12,11,9,0,10,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418180 : Forces 13 101 15 [1,4,0,3,0,11,9,12,10,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418181 : Forces 13 101 15 [1,4,14,3,0,11,9,12,10,7,6,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step418182 : Forces 13 101 15 [1,4,0,3,14,11,9,12,10,7,6,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step376952 : Forces 13 101 14 [1,4,0,3,0,11,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step418180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418181⟩, True.intro⟩, step418182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303166 : Forces 13 101 13 [1,4,0,3,0,11,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376952
  decide +kernel

theorem step210603 : Forces 13 101 12 [1,4,0,3,0,11,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step303163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303164⟩, True.intro⟩, step303165⟩, True.intro⟩, True.intro⟩, step303166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303167 : Forces 13 101 13 [1,4,0,3,0,0,9,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step303168 : Forces 13 101 13 [1,4,12,3,0,0,9,11,10,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303169 : Forces 13 101 13 [1,4,0,3,12,0,9,11,10,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303170 : Forces 13 101 13 [1,4,0,3,0,12,9,11,10,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step210604 : Forces 13 101 12 [1,4,0,3,0,0,9,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step303167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303168⟩, True.intro⟩, step303169⟩, step303170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134327 : Forces 13 101 11 [1,4,0,3,0,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step210600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210601⟩, True.intro⟩, step210602⟩, step210603⟩, True.intro⟩, step210604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74467 : Forces 13 101 10 [1,4,0,3,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step134322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134323⟩, True.intro⟩, step134324⟩, step134325⟩, True.intro⟩, step134326⟩, step134327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134328 : Forces 13 101 11 [1,4,0,3,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134329 : Forces 13 101 11 [1,4,10,3,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134330 : Forces 13 101 11 [1,4,0,3,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210605 : Forces 13 101 12 [1,4,0,3,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210606 : Forces 13 101 12 [1,4,11,3,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303171 : Forces 13 101 13 [1,4,0,3,11,10,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303172 : Forces 13 101 13 [1,4,12,3,11,10,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303173 : Forces 13 101 13 [1,4,0,3,11,10,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step303174 : Forces 13 101 13 [1,4,0,3,11,10,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step210607 : Forces 13 101 12 [1,4,0,3,11,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step303171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303173⟩, True.intro⟩, step303174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303175 : Forces 13 101 13 [1,4,0,3,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303176 : Forces 13 101 13 [1,4,12,3,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303177 : Forces 13 101 13 [1,4,0,3,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303178 : Forces 13 101 13 [1,4,0,3,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step210608 : Forces 13 101 12 [1,4,0,3,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step303175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303176⟩, True.intro⟩, step303177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303179 : Forces 13 101 13 [1,4,0,3,0,10,0,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303180 : Forces 13 101 13 [1,4,12,3,0,10,0,9,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303181 : Forces 13 101 13 [1,4,0,3,12,10,0,9,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418183 : Forces 13 101 15 [1,4,0,3,0,10,12,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418184 : Forces 13 101 15 [1,4,14,3,0,10,12,9,11,7,6,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418185 : Forces 13 101 15 [1,4,0,3,14,10,12,9,11,7,6,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step376953 : Forces 13 101 14 [1,4,0,3,0,10,12,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step418183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418184⟩, True.intro⟩, step418185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303182 : Forces 13 101 13 [1,4,0,3,0,10,12,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376953
  decide +kernel

theorem step210609 : Forces 13 101 12 [1,4,0,3,0,10,0,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step303179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303180⟩, True.intro⟩, step303181⟩, True.intro⟩, step303182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134331 : Forces 13 101 11 [1,4,0,3,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step210605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210606⟩, True.intro⟩, step210607⟩, True.intro⟩, step210608⟩, True.intro⟩, step210609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210610 : Forces 13 101 12 [1,4,0,3,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210611 : Forces 13 101 12 [1,4,11,3,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step303183 : Forces 13 101 13 [1,4,0,3,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step303184 : Forces 13 101 13 [1,4,12,3,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446632 : Forces 13 101 17 [1,4,0,3,11,12,10,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446633 : Forces 13 101 17 [1,4,16,3,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446634 : Forces 13 101 17 [1,4,0,3,11,12,10,9,16,7,6,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step438468 : Forces 13 101 16 [1,4,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step446632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418186 : Forces 13 101 15 [1,4,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step438468
  decide +kernel

theorem step376954 : Forces 13 101 14 [1,4,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step418186
  decide +kernel

theorem step303185 : Forces 13 101 13 [1,4,0,3,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376954
  decide +kernel

theorem step303186 : Forces 13 101 13 [1,4,0,3,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210612 : Forces 13 101 12 [1,4,0,3,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step303183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303184⟩, True.intro⟩, True.intro⟩, step303185⟩, True.intro⟩, True.intro⟩, step303186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303187 : Forces 13 101 13 [1,4,0,3,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303188 : Forces 13 101 13 [1,4,12,3,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303189 : Forces 13 101 13 [1,4,0,3,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303190 : Forces 13 101 13 [1,4,0,3,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210613 : Forces 13 101 12 [1,4,0,3,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step303187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303188⟩, True.intro⟩, step303189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303191 : Forces 13 101 13 [1,4,0,3,0,0,10,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step303192 : Forces 13 101 13 [1,4,12,3,0,0,10,9,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303193 : Forces 13 101 13 [1,4,0,3,12,0,10,9,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418187 : Forces 13 101 15 [1,4,0,3,0,12,10,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418188 : Forces 13 101 15 [1,4,14,3,0,12,10,9,11,7,6,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418189 : Forces 13 101 15 [1,4,0,3,14,12,10,9,11,7,6,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step376955 : Forces 13 101 14 [1,4,0,3,0,12,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step418187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418188⟩, True.intro⟩, step418189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303194 : Forces 13 101 13 [1,4,0,3,0,12,10,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step376955
  decide +kernel

theorem step210614 : Forces 13 101 12 [1,4,0,3,0,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step303191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303192⟩, True.intro⟩, step303193⟩, step303194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134332 : Forces 13 101 11 [1,4,0,3,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step210610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210611⟩, True.intro⟩, step210612⟩, step210613⟩, True.intro⟩, True.intro⟩, step210614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134333 : Forces 13 101 11 [1,4,0,3,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2689e31482c418820c2),(527,p 0x2689e314824418820c2),(526,p 0x2689a314824418820c2),(1053,p 0x1e6962948)] ?_
  decide +kernel

theorem step74468 : Forces 13 101 10 [1,4,0,3,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step134328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134329⟩, True.intro⟩, step134330⟩, step134331⟩, step134332⟩, True.intro⟩, step134333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134334 : Forces 13 101 11 [1,4,0,3,0,0,0,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step134335 : Forces 13 101 11 [1,4,10,3,0,0,0,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134336 : Forces 13 101 11 [1,4,0,3,10,0,0,0,9,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210615 : Forces 13 101 12 [1,4,0,3,0,10,0,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210616 : Forces 13 101 12 [1,4,11,3,0,10,0,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210617 : Forces 13 101 12 [1,4,0,3,11,10,0,0,9,7,6,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step303195 : Forces 13 101 13 [1,4,0,3,0,10,11,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303196 : Forces 13 101 13 [1,4,12,3,0,10,11,0,9,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303197 : Forces 13 101 13 [1,4,0,3,12,10,11,0,9,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303198 : Forces 13 101 13 [1,4,0,3,0,10,11,12,9,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step210618 : Forces 13 101 12 [1,4,0,3,0,10,11,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step303195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303196⟩, True.intro⟩, step303197⟩, True.intro⟩, True.intro⟩, step303198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210619 : Forces 13 101 12 [1,4,0,3,0,10,0,11,9,7,6,2] [] Required := by
  refine priced 10002 [(1333,p 0x1320e61e314824418820c2),(334,p 0x111ce61a314824418820c2),(1000,p 0x1ce7162948)] ?_
  decide +kernel

theorem step134337 : Forces 13 101 11 [1,4,0,3,0,10,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step210615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210616⟩, True.intro⟩, step210617⟩, True.intro⟩, step210618⟩, step210619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210620 : Forces 13 101 12 [1,4,0,3,0,0,10,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210621 : Forces 13 101 12 [1,4,11,3,0,0,10,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210622 : Forces 13 101 12 [1,4,0,3,11,0,10,0,9,7,6,2] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x26420e3c6314318824418820c2),(2857,p 0x8420318c)] ?_
  decide +kernel

theorem step303199 : Forces 13 101 13 [1,4,0,3,0,11,10,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303200 : Forces 13 101 13 [1,4,12,3,0,11,10,0,9,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303201 : Forces 13 101 13 [1,4,0,3,12,11,10,0,9,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303202 : Forces 13 101 13 [1,4,0,3,0,11,10,12,9,7,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step210623 : Forces 13 101 12 [1,4,0,3,0,11,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step303199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303200⟩, True.intro⟩, step303201⟩, True.intro⟩, True.intro⟩, step303202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210624 : Forces 13 101 12 [1,4,0,3,0,0,10,11,9,7,6,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134338 : Forces 13 101 11 [1,4,0,3,0,0,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step210620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210621⟩, True.intro⟩, step210622⟩, step210623⟩, True.intro⟩, step210624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134339 : Forces 13 101 11 [1,4,0,3,0,0,0,10,9,7,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2689e31482c418820c2),(527,p 0x2689e314824418820c2),(526,p 0x2689a314824418820c2),(1053,p 0x1e6962948)] ?_
  decide +kernel

theorem step74469 : Forces 13 101 10 [1,4,0,3,0,0,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step134334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134335⟩, True.intro⟩, step134336⟩, step134337⟩, step134338⟩, step134339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34883 : Forces 13 101 9 [1,4,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step74463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74464⟩, True.intro⟩, step74465⟩, step74466⟩, step74467⟩, step74468⟩, step74469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15515 : Forces 13 101 8 [1,4,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step34883
  decide +kernel

theorem step921 : Forces 13 101 5 [1,0,4,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(179,p 0x32cb2caa9a241481ca3162882),(90,p 0x32cb2aa689e39481ca3162882),(18,p 0x32cb2aa689e314818a3122082),(788,p 0x32cb2aa689a314818a3122082),(90,p 0x32cb29a689a314818a3122082),(18,p 0x32caa9a689a314818a3122082),(376,p 0x32ca69a6896294814a3122082),(18,p 0x32ca68a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step922 : Forces 13 101 5 [1,0,0,3,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(329,p 0x32cb2caa89062883106962882),(66,p 0x32cb2ca689062883105962882),(263,p 0x32cb2ca689062873105962882),(66,p 0x32cb2aa689062873105962882),(197,p 0x32cb2aa688e62873105962882),(197,p 0x32cb29a688e62873105922082),(724,p 0x1955344f18c60a1082)] ?_
  decide +kernel

theorem step2861 : Forces 13 101 6 [1,0,0,3,0,4,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step15516 : Forces 13 101 8 [1,5,0,3,0,4,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step15517 : Forces 13 101 8 [1,5,7,3,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 5001 [(278,p 0xcb2caaa94730f18a40c51852882942),(833,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step15518 : Forces 13 101 8 [1,5,0,3,7,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step34884 : Forces 13 101 9 [1,5,0,3,0,4,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step34885 : Forces 13 101 9 [1,5,8,3,0,4,7,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step34886 : Forces 13 101 9 [1,5,0,3,8,4,7,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step74470 : Forces 13 101 10 [1,5,0,3,0,4,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74471 : Forces 13 101 10 [1,5,9,3,0,4,7,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step74472 : Forces 13 101 10 [1,5,0,3,9,4,7,8,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step74473 : Forces 13 101 10 [1,5,0,3,0,4,7,8,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step134340 : Forces 13 101 11 [1,5,0,3,0,4,7,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134341 : Forces 13 101 11 [1,5,10,3,0,4,7,8,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step134342 : Forces 13 101 11 [1,5,0,3,10,4,7,8,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step134343 : Forces 13 101 11 [1,5,0,3,0,4,7,8,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step134344 : Forces 13 101 11 [1,5,0,3,0,4,7,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step74474 : Forces 13 101 10 [1,5,0,3,0,4,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step134340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134341⟩, True.intro⟩, step134342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134343⟩, True.intro⟩, step134344⟩, True.intro⟩
  decide +kernel

theorem step74475 : Forces 13 101 10 [1,5,0,3,0,4,7,8,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step34887 : Forces 13 101 9 [1,5,0,3,0,4,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step74470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74471⟩, True.intro⟩, step74472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74473⟩, step74474⟩, step74475⟩, True.intro⟩
  decide +kernel

theorem step34888 : Forces 13 101 9 [1,5,0,3,0,4,7,0,8,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step74476 : Forces 13 101 10 [1,5,0,3,0,4,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74477 : Forces 13 101 10 [1,5,9,3,0,4,7,0,0,8,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step74478 : Forces 13 101 10 [1,5,0,3,9,4,7,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d46552907128308414420834518828c2),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step134345 : Forces 13 101 11 [1,5,0,3,0,4,7,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134346 : Forces 13 101 11 [1,5,10,3,0,4,7,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step134347 : Forces 13 101 11 [1,5,0,3,10,4,7,9,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step134348 : Forces 13 101 11 [1,5,0,3,0,4,7,9,10,8,0,2] [] Required := by
  refine priced 10002 [(441,p 0x64c5a862d2316826394834618820c2),(147,p 0x64c5a862d231681e314824418820c2),(687,p 0x3262d431691e314824418820c2),(49,p 0x3262d431691e31481c318818c2),(147,p 0xc5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134349 : Forces 13 101 11 [1,5,0,3,0,4,7,9,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step74479 : Forces 13 101 10 [1,5,0,3,0,4,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step134345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134346⟩, True.intro⟩, step134347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134348⟩, True.intro⟩, step134349⟩, True.intro⟩
  decide +kernel

theorem step74480 : Forces 13 101 10 [1,5,0,3,0,4,7,0,9,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74481 : Forces 13 101 10 [1,5,0,3,0,4,7,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step34889 : Forces 13 101 9 [1,5,0,3,0,4,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step74476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74477⟩, True.intro⟩, step74478⟩, True.intro⟩, True.intro⟩, step74479⟩, step74480⟩, True.intro⟩, step74481⟩, True.intro⟩
  decide +kernel

theorem step74482 : Forces 13 101 10 [1,5,0,3,0,4,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74483 : Forces 13 101 10 [1,5,9,3,0,4,7,0,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step74484 : Forces 13 101 10 [1,5,0,3,9,4,7,0,0,0,8,2] [] Required := by
  refine priced 9997 [(370,p 0x19659290714830941442083c718838c2),(741,p 0x6554c841c420c24418820c2),(1852,p 0xaa64210),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step303203 : Forces 13 101 13 [1,5,0,3,0,4,7,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303204 : Forces 13 101 13 [1,5,12,3,0,4,7,9,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step303205 : Forces 13 101 13 [1,5,0,3,12,4,7,9,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step376956 : Forces 13 101 14 [1,5,0,3,0,4,7,9,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step376957 : Forces 13 101 14 [1,5,13,3,0,4,7,9,12,0,8,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step376958 : Forces 13 101 14 [1,5,0,3,13,4,7,9,12,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step376959 : Forces 13 101 14 [1,5,0,3,0,4,7,9,12,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step303206 : Forces 13 101 13 [1,5,0,3,0,4,7,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step376956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376957⟩, True.intro⟩, step376958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303207 : Forces 13 101 13 [1,5,0,3,0,4,7,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210625 : Forces 13 101 12 [1,5,0,3,0,4,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step303203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303204⟩, True.intro⟩, step303205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303206⟩, step303207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134350 : Forces 13 101 11 [1,5,0,3,0,4,7,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step210625
  decide +kernel

theorem step74485 : Forces 13 101 10 [1,5,0,3,0,4,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134350
  decide +kernel

theorem step74486 : Forces 13 101 10 [1,5,0,3,0,4,7,0,9,0,8,2] [] Required := by
  refine priced 10003 [(625,p 0x1931492a4a0e25061e39482c418820c2),(313,p 0x1931492a4a0e25061e394824418820c2),(312,p 0x193149264a0e25061e394824418820c2),(313,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step303208 : Forces 13 101 13 [1,5,0,3,0,4,7,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303209 : Forces 13 101 13 [1,5,12,3,0,4,7,0,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303210 : Forces 13 101 13 [1,5,0,3,12,4,7,0,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303211 : Forces 13 101 13 [1,5,0,3,0,4,7,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step303212 : Forces 13 101 13 [1,5,0,3,0,4,7,0,12,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step210626 : Forces 13 101 12 [1,5,0,3,0,4,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step303208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303209⟩, True.intro⟩, step303210⟩, True.intro⟩, True.intro⟩, step303211⟩, step303212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134351 : Forces 13 101 11 [1,5,0,3,0,4,7,0,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step210626
  decide +kernel

theorem step74487 : Forces 13 101 10 [1,5,0,3,0,4,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134351
  decide +kernel

theorem step34890 : Forces 13 101 9 [1,5,0,3,0,4,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step74482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74483⟩, True.intro⟩, step74484⟩, True.intro⟩, True.intro⟩, step74485⟩, step74486⟩, step74487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15519 : Forces 13 101 8 [1,5,0,3,0,4,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step34884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34885⟩, True.intro⟩, step34886⟩, True.intro⟩, True.intro⟩, step34887⟩, step34888⟩, step34889⟩, step34890⟩, True.intro⟩
  decide +kernel

end Pure13L101
