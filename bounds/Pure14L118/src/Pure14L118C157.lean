import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13705 : Forces 14 118 10 [1,6,0,0,0,0,0,8,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step26536 : Forces 14 118 11 [1,6,9,0,0,0,0,8,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step26537 : Forces 14 118 11 [1,6,9,10,0,0,0,8,0,4,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8c94941544f18a40a51852882942)] ?_
  decide +kernel

theorem step49019 : Forces 14 118 12 [1,6,9,0,10,0,0,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step49020 : Forces 14 118 12 [1,6,9,11,10,0,0,8,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step87100 : Forces 14 118 13 [1,6,9,0,10,11,0,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87101 : Forces 14 118 13 [1,6,9,12,10,11,0,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step133014 : Forces 14 118 14 [1,6,9,0,10,11,12,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133015 : Forces 14 118 14 [1,6,9,13,10,11,12,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step133016 : Forces 14 118 14 [1,6,9,0,10,11,12,8,13,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step133017 : Forces 14 118 14 [1,6,9,0,10,11,12,8,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87102 : Forces 14 118 13 [1,6,9,0,10,11,12,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133016⟩, True.intro⟩, step133017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87103 : Forces 14 118 13 [1,6,9,0,10,11,0,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87104 : Forces 14 118 13 [1,6,9,0,10,11,0,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step49021 : Forces 14 118 12 [1,6,9,0,10,11,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87101⟩, True.intro⟩, True.intro⟩, step87102⟩, True.intro⟩, step87103⟩, True.intro⟩, step87104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87105 : Forces 14 118 13 [1,6,9,0,10,0,11,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step87106 : Forces 14 118 13 [1,6,9,12,10,0,11,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step133018 : Forces 14 118 14 [1,6,9,0,10,12,11,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133019 : Forces 14 118 14 [1,6,9,13,10,12,11,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step133020 : Forces 14 118 14 [1,6,9,0,10,12,11,8,13,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a468a41852082902)] ?_
  decide +kernel

theorem step133021 : Forces 14 118 14 [1,6,9,0,10,12,11,8,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87107 : Forces 14 118 13 [1,6,9,0,10,12,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133020⟩, True.intro⟩, step133021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87108 : Forces 14 118 13 [1,6,9,0,10,0,11,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87109 : Forces 14 118 13 [1,6,9,0,10,0,11,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step49022 : Forces 14 118 12 [1,6,9,0,10,0,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87106⟩, True.intro⟩, step87107⟩, True.intro⟩, True.intro⟩, step87108⟩, True.intro⟩, step87109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49023 : Forces 14 118 12 [1,6,9,0,10,0,0,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step49024 : Forces 14 118 12 [1,6,9,0,10,0,0,8,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26538 : Forces 14 118 11 [1,6,9,0,10,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49020⟩, True.intro⟩, step49021⟩, step49022⟩, True.intro⟩, step49023⟩, True.intro⟩, step49024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49025 : Forces 14 118 12 [1,6,9,0,0,10,0,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49026 : Forces 14 118 12 [1,6,9,11,0,10,0,8,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87110 : Forces 14 118 13 [1,6,9,0,11,10,0,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87111 : Forces 14 118 13 [1,6,9,12,11,10,0,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step133022 : Forces 14 118 14 [1,6,9,0,11,10,12,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133023 : Forces 14 118 14 [1,6,9,13,11,10,12,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step133024 : Forces 14 118 14 [1,6,9,0,11,10,12,8,13,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step133025 : Forces 14 118 14 [1,6,9,0,11,10,12,8,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87112 : Forces 14 118 13 [1,6,9,0,11,10,12,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133024⟩, True.intro⟩, step133025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87113 : Forces 14 118 13 [1,6,9,0,11,10,0,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87114 : Forces 14 118 13 [1,6,9,0,11,10,0,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step49027 : Forces 14 118 12 [1,6,9,0,11,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87111⟩, True.intro⟩, True.intro⟩, step87112⟩, True.intro⟩, step87113⟩, True.intro⟩, step87114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87115 : Forces 14 118 13 [1,6,9,0,0,10,11,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87116 : Forces 14 118 13 [1,6,9,12,0,10,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step133026 : Forces 14 118 14 [1,6,9,0,12,10,11,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133027 : Forces 14 118 14 [1,6,9,13,12,10,11,8,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step133028 : Forces 14 118 14 [1,6,9,0,12,10,11,8,13,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step133029 : Forces 14 118 14 [1,6,9,0,12,10,11,8,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87117 : Forces 14 118 13 [1,6,9,0,12,10,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133028⟩, True.intro⟩, step133029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87118 : Forces 14 118 13 [1,6,9,0,0,10,11,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87119 : Forces 14 118 13 [1,6,9,0,0,10,11,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step49028 : Forces 14 118 12 [1,6,9,0,0,10,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87116⟩, step87117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87118⟩, True.intro⟩, step87119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49029 : Forces 14 118 12 [1,6,9,0,0,10,0,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step49030 : Forces 14 118 12 [1,6,9,0,0,10,0,8,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26539 : Forces 14 118 11 [1,6,9,0,0,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49026⟩, step49027⟩, True.intro⟩, step49028⟩, True.intro⟩, step49029⟩, True.intro⟩, step49030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26540 : Forces 14 118 11 [1,6,9,0,0,0,10,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step26541 : Forces 14 118 11 [1,6,9,0,0,0,0,8,10,4,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad235682aaa678c41862083102),(1,p 0x6cd5a86ad235682aaa678c41852082902),(1,p 0x6cd5a86ad235682a9a268c41852082902),(1,p 0x1b2d6a2689a58841842082102),(1,p 0x226962108)] ?_
  decide +kernel

theorem step26542 : Forces 14 118 11 [1,6,9,0,0,0,0,8,0,4,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13706 : Forces 14 118 10 [1,6,9,0,0,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26537⟩, step26538⟩, step26539⟩, step26540⟩, True.intro⟩, step26541⟩, True.intro⟩, step26542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13707 : Forces 14 118 10 [1,6,0,9,0,0,0,8,0,4,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step26543 : Forces 14 118 11 [1,6,0,0,9,0,0,8,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step49031 : Forces 14 118 12 [1,6,10,0,9,0,0,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step49032 : Forces 14 118 12 [1,6,10,11,9,0,0,8,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step87120 : Forces 14 118 13 [1,6,10,0,9,11,0,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87121 : Forces 14 118 13 [1,6,10,12,9,11,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step87122 : Forces 14 118 13 [1,6,10,0,9,11,12,8,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step87123 : Forces 14 118 13 [1,6,10,0,9,11,0,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87124 : Forces 14 118 13 [1,6,10,0,9,11,0,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step49033 : Forces 14 118 12 [1,6,10,0,9,11,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87121⟩, True.intro⟩, True.intro⟩, step87122⟩, True.intro⟩, step87123⟩, True.intro⟩, step87124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87125 : Forces 14 118 13 [1,6,10,0,9,0,11,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step87126 : Forces 14 118 13 [1,6,10,12,9,0,11,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step133030 : Forces 14 118 14 [1,6,10,0,9,12,11,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133031 : Forces 14 118 14 [1,6,10,13,9,12,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step133032 : Forces 14 118 14 [1,6,10,0,9,12,11,8,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step133033 : Forces 14 118 14 [1,6,10,0,9,12,11,8,0,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step87127 : Forces 14 118 13 [1,6,10,0,9,12,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133032⟩, True.intro⟩, step133033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87128 : Forces 14 118 13 [1,6,10,0,9,0,11,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87129 : Forces 14 118 13 [1,6,10,0,9,0,11,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step49034 : Forces 14 118 12 [1,6,10,0,9,0,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87126⟩, True.intro⟩, step87127⟩, True.intro⟩, True.intro⟩, step87128⟩, True.intro⟩, step87129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49035 : Forces 14 118 12 [1,6,10,0,9,0,0,8,11,4,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x366ad4356918b4154c831468c41852082902),(455,p 0x4463182108),(454,p 0x3c63182108),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step49036 : Forces 14 118 12 [1,6,10,0,9,0,0,8,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26544 : Forces 14 118 11 [1,6,10,0,9,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49032⟩, True.intro⟩, step49033⟩, step49034⟩, True.intro⟩, step49035⟩, True.intro⟩, step49036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26545 : Forces 14 118 11 [1,6,0,10,9,0,0,8,0,4,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step49037 : Forces 14 118 12 [1,6,0,0,9,10,0,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step87130 : Forces 14 118 13 [1,6,11,0,9,10,0,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87131 : Forces 14 118 13 [1,6,11,12,9,10,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step133034 : Forces 14 118 14 [1,6,11,0,9,10,12,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133035 : Forces 14 118 14 [1,6,11,13,9,10,12,8,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step133036 : Forces 14 118 14 [1,6,11,0,9,10,12,8,13,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step133037 : Forces 14 118 14 [1,6,11,0,9,10,12,8,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step87132 : Forces 14 118 13 [1,6,11,0,9,10,12,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133036⟩, True.intro⟩, step133037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87133 : Forces 14 118 13 [1,6,11,0,9,10,0,8,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87134 : Forces 14 118 13 [1,6,11,0,9,10,0,8,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step49038 : Forces 14 118 12 [1,6,11,0,9,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87131⟩, True.intro⟩, True.intro⟩, step87132⟩, True.intro⟩, step87133⟩, True.intro⟩, step87134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49039 : Forces 14 118 12 [1,6,0,11,9,10,0,8,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step49040 : Forces 14 118 12 [1,6,0,0,9,10,11,8,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step49041 : Forces 14 118 12 [1,6,0,0,9,10,0,8,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step49042 : Forces 14 118 12 [1,6,0,0,9,10,0,8,0,4,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26546 : Forces 14 118 11 [1,6,0,0,9,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49038⟩, step49039⟩, True.intro⟩, True.intro⟩, step49040⟩, True.intro⟩, step49041⟩, True.intro⟩, step49042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49043 : Forces 14 118 12 [1,6,0,0,9,0,10,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step49044 : Forces 14 118 12 [1,6,11,0,9,0,10,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step49045 : Forces 14 118 12 [1,6,0,11,9,0,10,8,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step87135 : Forces 14 118 13 [1,6,0,0,9,11,10,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87136 : Forces 14 118 13 [1,6,12,0,9,11,10,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step87137 : Forces 14 118 13 [1,6,0,12,9,11,10,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step87138 : Forces 14 118 13 [1,6,0,0,9,11,10,8,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step87139 : Forces 14 118 13 [1,6,0,0,9,11,10,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step49046 : Forces 14 118 12 [1,6,0,0,9,11,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87136⟩, step87137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87138⟩, True.intro⟩, step87139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49047 : Forces 14 118 12 [1,6,0,0,9,0,10,8,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step49048 : Forces 14 118 12 [1,6,0,0,9,0,10,8,0,4,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step26547 : Forces 14 118 11 [1,6,0,0,9,0,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49044⟩, step49045⟩, True.intro⟩, step49046⟩, True.intro⟩, True.intro⟩, step49047⟩, True.intro⟩, step49048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26548 : Forces 14 118 11 [1,6,0,0,9,0,0,8,10,4,0,2,3] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34518828c2),(2,p 0x6cd5a86ad22d682a990628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step26549 : Forces 14 118 11 [1,6,0,0,9,0,0,8,0,4,10,2,3] [] Required := by
  refine priced 10001 [(517,p 0x1b2d282a990628f34518828c2),(62,p 0x17292826890628f2c518828c2),(27,p 0x1729282688e628d2c518828c2),(418,p 0x1729282688e628d24418820c2),(27,p 0x1725282678e628d24418820c2),(10,p 0x1325282278c628d1c318818c2),(99,p 0x1325282278c628b1c318818c2),(275,p 0x1325282278c62891c318818c2),(10,p 0x1325282268c62891c318818c2),(79,p 0x992941134631448e18c4),(10,p 0x4a5244631848e18c4),(179,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step13708 : Forces 14 118 10 [1,6,0,0,9,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26544⟩, step26545⟩, True.intro⟩, step26546⟩, step26547⟩, True.intro⟩, step26548⟩, True.intro⟩, step26549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26550 : Forces 14 118 11 [1,6,0,0,0,9,0,8,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step49049 : Forces 14 118 12 [1,6,10,0,0,9,0,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49050 : Forces 14 118 12 [1,6,10,11,0,9,0,8,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87140 : Forces 14 118 13 [1,6,10,0,11,9,0,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87141 : Forces 14 118 13 [1,6,10,12,11,9,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step87142 : Forces 14 118 13 [1,6,10,0,11,9,12,8,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step87143 : Forces 14 118 13 [1,6,10,0,11,9,0,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87144 : Forces 14 118 13 [1,6,10,0,11,9,0,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step49051 : Forces 14 118 12 [1,6,10,0,11,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87141⟩, True.intro⟩, True.intro⟩, step87142⟩, True.intro⟩, step87143⟩, True.intro⟩, step87144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87145 : Forces 14 118 13 [1,6,10,0,0,9,11,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87146 : Forces 14 118 13 [1,6,10,12,0,9,11,8,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step133038 : Forces 14 118 14 [1,6,10,0,12,9,11,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133039 : Forces 14 118 14 [1,6,10,13,12,9,11,8,0,4,0,2,3] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c),(285,p 0x6cd5a8b94940a49c4a4c),(858,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step133040 : Forces 14 118 14 [1,6,10,0,12,9,11,8,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step133041 : Forces 14 118 14 [1,6,10,0,12,9,11,8,0,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step87147 : Forces 14 118 13 [1,6,10,0,12,9,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133040⟩, True.intro⟩, step133041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87148 : Forces 14 118 13 [1,6,10,0,0,9,11,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87149 : Forces 14 118 13 [1,6,10,0,0,9,11,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step49052 : Forces 14 118 12 [1,6,10,0,0,9,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87146⟩, step87147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87148⟩, True.intro⟩, step87149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49053 : Forces 14 118 12 [1,6,10,0,0,9,0,8,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41524e62278c41852082902)] ?_
  decide +kernel

theorem step49054 : Forces 14 118 12 [1,6,10,0,0,9,0,8,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26551 : Forces 14 118 11 [1,6,10,0,0,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49050⟩, step49051⟩, True.intro⟩, step49052⟩, True.intro⟩, step49053⟩, True.intro⟩, step49054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26552 : Forces 14 118 11 [1,6,0,10,0,9,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(96,p 0x6cd5a8d9a941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834518828c2),(193,p 0x6cd5a8d98941528e622394834518828c2),(192,p 0x6cd5a8a94941320e61e31482c418820c2),(385,p 0x6cd5a8a94941320e61e314824418820c2),(192,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step49055 : Forces 14 118 12 [1,6,0,0,10,9,0,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step87150 : Forces 14 118 13 [1,6,11,0,10,9,0,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87151 : Forces 14 118 13 [1,6,11,12,10,9,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step133042 : Forces 14 118 14 [1,6,11,0,10,9,12,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133043 : Forces 14 118 14 [1,6,11,13,10,9,12,8,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step133044 : Forces 14 118 14 [1,6,11,0,10,9,12,8,13,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step133045 : Forces 14 118 14 [1,6,11,0,10,9,12,8,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step87152 : Forces 14 118 13 [1,6,11,0,10,9,12,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133044⟩, True.intro⟩, step133045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87153 : Forces 14 118 13 [1,6,11,0,10,9,0,8,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87154 : Forces 14 118 13 [1,6,11,0,10,9,0,8,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step49056 : Forces 14 118 12 [1,6,11,0,10,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87151⟩, True.intro⟩, True.intro⟩, step87152⟩, True.intro⟩, step87153⟩, True.intro⟩, step87154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49057 : Forces 14 118 12 [1,6,0,11,10,9,0,8,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step49058 : Forces 14 118 12 [1,6,0,0,10,9,11,8,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step49059 : Forces 14 118 12 [1,6,0,0,10,9,0,8,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step49060 : Forces 14 118 12 [1,6,0,0,10,9,0,8,0,4,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26553 : Forces 14 118 11 [1,6,0,0,10,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49056⟩, step49057⟩, True.intro⟩, True.intro⟩, step49058⟩, True.intro⟩, step49059⟩, True.intro⟩, step49060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49061 : Forces 14 118 12 [1,6,0,0,0,9,10,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step49062 : Forces 14 118 12 [1,6,11,0,0,9,10,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step49063 : Forces 14 118 12 [1,6,0,11,0,9,10,8,0,4,0,2,3] [] Required := by
  refine priced 10006 [(152,p 0x366ad46cd4a0524e292622414834518828c2),(303,p 0x366ad46ca4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87155 : Forces 14 118 13 [1,6,0,0,11,9,10,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87156 : Forces 14 118 13 [1,6,12,0,11,9,10,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step133046 : Forces 14 118 14 [1,6,0,12,11,9,10,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133047 : Forces 14 118 14 [1,6,13,12,11,9,10,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step133048 : Forces 14 118 14 [1,6,0,12,11,9,10,8,13,4,0,2,3] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133049 : Forces 14 118 14 [1,6,0,12,11,9,10,8,0,4,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step87157 : Forces 14 118 13 [1,6,0,12,11,9,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133048⟩, True.intro⟩, step133049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87158 : Forces 14 118 13 [1,6,0,0,11,9,10,8,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step87159 : Forces 14 118 13 [1,6,0,0,11,9,10,8,0,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step49064 : Forces 14 118 12 [1,6,0,0,11,9,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87156⟩, step87157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87158⟩, True.intro⟩, step87159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49065 : Forces 14 118 12 [1,6,0,0,0,9,10,8,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step49066 : Forces 14 118 12 [1,6,0,0,0,9,10,8,0,4,11,2,3] [] Required := by
  refine priced 10002 [(517,p 0xd96940a49c4a4c44f34518828c2),(62,p 0x5ca4a04a4e44f2c518828c2),(27,p 0x5ca4a04a4e3cd2c518828c2),(418,p 0x5ca4a04a4e3cd24418820c2),(27,p 0x5c94a04a4e3cd24418820c2),(10,p 0x264a5034d1c318818c2),(99,p 0x264a5034b1c318818c2),(285,p 0x264a503491c318818c2),(79,p 0x1325281a48e18c4),(10,p 0x25291648e18c4),(179,p 0x2529162108)] ?_
  decide +kernel

theorem step26554 : Forces 14 118 11 [1,6,0,0,0,9,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49062⟩, step49063⟩, step49064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49065⟩, True.intro⟩, step49066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26555 : Forces 14 118 11 [1,6,0,0,0,9,0,8,10,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad235682a51cc4cf34518828c2)] ?_
  decide +kernel

theorem step26556 : Forces 14 118 11 [1,6,0,0,0,9,0,8,0,4,10,2,3] [] Required := by
  refine priced 10002 [(517,p 0x1b2d282a49cc44f34518828c2),(62,p 0x1729282641cc44f2c518828c2),(27,p 0x1729282641cc3cd2c518828c2),(418,p 0x1729282641cc3cd24418820c2),(27,p 0x1725282639cc3cd24418820c2),(10,p 0x1325282239cc34d1c318818c2),(99,p 0x1325282239cc34b1c318818c2),(275,p 0x1325282239cc3491c318818c2),(10,p 0x4c94a041ce3491c318818c2),(79,p 0x264a5020e71a48e18c4),(10,p 0x4a5220e71648e18c4),(179,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step13709 : Forces 14 118 10 [1,6,0,0,0,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26551⟩, step26552⟩, step26553⟩, True.intro⟩, step26554⟩, True.intro⟩, step26555⟩, True.intro⟩, step26556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26557 : Forces 14 118 11 [1,6,0,0,0,0,9,8,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step26558 : Forces 14 118 11 [1,6,10,0,0,0,9,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step26559 : Forces 14 118 11 [1,6,0,10,0,0,9,8,0,4,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49caa2414834518828c2),(833,p 0x6cd5a8a94940949c89e31482c418820c2)] ?_
  decide +kernel

theorem step49067 : Forces 14 118 12 [1,6,0,0,10,0,9,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step49068 : Forces 14 118 12 [1,6,11,0,10,0,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step49069 : Forces 14 118 12 [1,6,0,11,10,0,9,8,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step87160 : Forces 14 118 13 [1,6,0,0,10,11,9,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step133050 : Forces 14 118 14 [1,6,12,0,10,11,9,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133051 : Forces 14 118 14 [1,6,12,13,10,11,9,8,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step133052 : Forces 14 118 14 [1,6,12,0,10,11,9,8,13,4,0,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133053 : Forces 14 118 14 [1,6,12,0,10,11,9,8,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step87161 : Forces 14 118 13 [1,6,12,0,10,11,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133052⟩, True.intro⟩, step133053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133054 : Forces 14 118 14 [1,6,0,12,10,11,9,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133055 : Forces 14 118 14 [1,6,13,12,10,11,9,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step133056 : Forces 14 118 14 [1,6,0,12,10,11,9,8,13,4,0,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133057 : Forces 14 118 14 [1,6,0,12,10,11,9,8,0,4,13,2,3] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step87162 : Forces 14 118 13 [1,6,0,12,10,11,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133056⟩, True.intro⟩, step133057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87163 : Forces 14 118 13 [1,6,0,0,10,11,9,8,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step87164 : Forces 14 118 13 [1,6,0,0,10,11,9,8,0,4,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49070 : Forces 14 118 12 [1,6,0,0,10,11,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87161⟩, step87162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87163⟩, True.intro⟩, step87164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49071 : Forces 14 118 12 [1,6,0,0,10,0,9,8,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step49072 : Forces 14 118 12 [1,6,0,0,10,0,9,8,0,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step26560 : Forces 14 118 11 [1,6,0,0,10,0,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49068⟩, step49069⟩, True.intro⟩, step49070⟩, True.intro⟩, True.intro⟩, step49071⟩, True.intro⟩, step49072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49073 : Forces 14 118 12 [1,6,0,0,0,10,9,8,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step49074 : Forces 14 118 12 [1,6,11,0,0,10,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step49075 : Forces 14 118 12 [1,6,0,11,0,10,9,8,0,4,0,2,3] [] Required := by
  refine priced 10006 [(152,p 0x366ad46cd4a0524e292622414834518828c2),(303,p 0x366ad46ca4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87165 : Forces 14 118 13 [1,6,0,0,11,10,9,8,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87166 : Forces 14 118 13 [1,6,12,0,11,10,9,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step133058 : Forces 14 118 14 [1,6,0,12,11,10,9,8,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133059 : Forces 14 118 14 [1,6,13,12,11,10,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step133060 : Forces 14 118 14 [1,6,0,12,11,10,9,8,13,4,0,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133061 : Forces 14 118 14 [1,6,0,12,11,10,9,8,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step87167 : Forces 14 118 13 [1,6,0,12,11,10,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133060⟩, True.intro⟩, step133061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87168 : Forces 14 118 13 [1,6,0,0,11,10,9,8,12,4,0,2,3] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step87169 : Forces 14 118 13 [1,6,0,0,11,10,9,8,0,4,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49076 : Forces 14 118 12 [1,6,0,0,11,10,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87166⟩, step87167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87168⟩, True.intro⟩, step87169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49077 : Forces 14 118 12 [1,6,0,0,0,10,9,8,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step49078 : Forces 14 118 12 [1,6,0,0,0,10,9,8,0,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step26561 : Forces 14 118 11 [1,6,0,0,0,10,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49074⟩, step49075⟩, step49076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49077⟩, True.intro⟩, step49078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26562 : Forces 14 118 11 [1,6,0,0,0,0,9,8,10,4,0,2,3] [] Required := by
  refine priced 100 [(1,p 0x366ad4356918b41544f34618830c2),(1,p 0x366ad4356916b41544f34518828c2),(3,p 0x366ad4356916b41344f34518828c2),(1,p 0x1b356a1ab49344f34518828c2),(1,p 0x1b356a1ab49144d2c418820c2),(1,p 0x1b356a16b49144d2c418820c2),(3,p 0xd9ab5113cb24418820c2),(1,p 0xd9ab5113cb24318818c2),(2,p 0x34529418c6)] ?_
  decide +kernel

theorem step26563 : Forces 14 118 11 [1,6,0,0,0,0,9,8,0,4,10,2,3] [] Required := by
  refine priced 4998 [(128,p 0x1b352818939144d2c518828c2),(641,p 0x1529281293913cd24418820c2)] ?_
  decide +kernel

theorem step13710 : Forces 14 118 10 [1,6,0,0,0,0,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26558⟩, step26559⟩, step26560⟩, step26561⟩, True.intro⟩, True.intro⟩, step26562⟩, True.intro⟩, step26563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13711 : Forces 14 118 10 [1,6,0,0,0,0,0,8,9,4,0,2,3] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13712 : Forces 14 118 10 [1,6,0,0,0,0,0,8,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6489 : Forces 14 118 9 [1,6,0,0,0,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13706⟩, step13707⟩, step13708⟩, step13709⟩, step13710⟩, True.intro⟩, step13711⟩, True.intro⟩, step13712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6490 : Forces 14 118 9 [1,6,0,0,0,0,0,0,8,4,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab49955544f34518828c2),(2,p 0x1b356a1ab49755344f34518828c2),(1,p 0x1b356a1ab4955513cd2c418820c2),(1,p 0x44f34529418c6),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step6491 : Forces 14 118 9 [1,6,0,0,0,0,0,0,0,4,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d755344f34518828c2),(2,p 0x5554d13cd24418820c2),(2,p 0x4d344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
