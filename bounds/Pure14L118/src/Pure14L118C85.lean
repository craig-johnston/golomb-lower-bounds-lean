import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24628 : Forces 14 118 11 [1,6,8,0,4,0,9,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24629 : Forces 14 118 11 [1,6,8,10,4,0,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step24630 : Forces 14 118 11 [1,6,8,0,4,10,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step45602 : Forces 14 118 12 [1,6,8,0,4,0,9,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step45603 : Forces 14 118 12 [1,6,8,11,4,0,9,10,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step45604 : Forces 14 118 12 [1,6,8,0,4,11,9,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84117 : Forces 14 118 13 [1,6,8,0,4,0,9,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84118 : Forces 14 118 13 [1,6,8,12,4,0,9,10,11,0,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step84119 : Forces 14 118 13 [1,6,8,0,4,12,9,10,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step131485 : Forces 14 118 14 [1,6,8,0,4,0,9,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131486 : Forces 14 118 14 [1,6,8,13,4,0,9,10,11,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180508 : Forces 14 118 17 [1,6,8,0,4,13,9,10,11,12,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180509 : Forces 14 118 17 [1,6,8,16,4,13,9,10,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step180510 : Forces 14 118 17 [1,6,8,0,4,13,9,10,11,12,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173400 : Forces 14 118 16 [1,6,8,0,4,13,9,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step180508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160044 : Forces 14 118 15 [1,6,8,0,4,13,9,10,11,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173400
  decide +kernel

theorem step131487 : Forces 14 118 14 [1,6,8,0,4,13,9,10,11,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160044
  decide +kernel

theorem step131488 : Forces 14 118 14 [1,6,8,0,4,0,9,10,11,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84120 : Forces 14 118 13 [1,6,8,0,4,0,9,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131486⟩, True.intro⟩, step131487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84121 : Forces 14 118 13 [1,6,8,0,4,0,9,10,11,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45605 : Forces 14 118 12 [1,6,8,0,4,0,9,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84118⟩, True.intro⟩, step84119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84120⟩, step84121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84122 : Forces 14 118 13 [1,6,8,0,4,0,9,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84123 : Forces 14 118 13 [1,6,8,12,4,0,9,10,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131489 : Forces 14 118 14 [1,6,8,0,4,12,9,10,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131490 : Forces 14 118 14 [1,6,8,13,4,12,9,10,0,11,0,2,3] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step184796 : Forces 14 118 18 [1,6,8,0,4,12,9,10,13,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184797 : Forces 14 118 18 [1,6,8,17,4,12,9,10,13,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step184798 : Forces 14 118 18 [1,6,8,0,4,12,9,10,13,11,17,2,3] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step180511 : Forces 14 118 17 [1,6,8,0,4,12,9,10,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step184796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173401 : Forces 14 118 16 [1,6,8,0,4,12,9,10,13,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180511
  decide +kernel

theorem step160045 : Forces 14 118 15 [1,6,8,0,4,12,9,10,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173401
  decide +kernel

theorem step131491 : Forces 14 118 14 [1,6,8,0,4,12,9,10,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160045
  decide +kernel

theorem step131492 : Forces 14 118 14 [1,6,8,0,4,12,9,10,0,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84124 : Forces 14 118 13 [1,6,8,0,4,12,9,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step131489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131491⟩, True.intro⟩, step131492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131493 : Forces 14 118 14 [1,6,8,0,4,0,9,10,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131494 : Forces 14 118 14 [1,6,8,13,4,0,9,10,12,11,0,2,3] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step131495 : Forces 14 118 14 [1,6,8,0,4,13,9,10,12,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step131496 : Forces 14 118 14 [1,6,8,0,4,0,9,10,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84125 : Forces 14 118 13 [1,6,8,0,4,0,9,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131494⟩, True.intro⟩, step131495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84126 : Forces 14 118 13 [1,6,8,0,4,0,9,10,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45606 : Forces 14 118 12 [1,6,8,0,4,0,9,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84123⟩, True.intro⟩, step84124⟩, True.intro⟩, True.intro⟩, step84125⟩, True.intro⟩, step84126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45607 : Forces 14 118 12 [1,6,8,0,4,0,9,10,0,0,11,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1b6ca4a0524e44831468a41852082902),(2000,p 0x2a4a523463142908),(1333,p 0x5494a4318c)] ?_
  decide +kernel

theorem step24631 : Forces 14 118 11 [1,6,8,0,4,0,9,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45603⟩, True.intro⟩, step45604⟩, True.intro⟩, True.intro⟩, step45605⟩, step45606⟩, step45607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45608 : Forces 14 118 12 [1,6,8,0,4,0,9,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45609 : Forces 14 118 12 [1,6,8,11,4,0,9,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step45610 : Forces 14 118 12 [1,6,8,0,4,11,9,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84127 : Forces 14 118 13 [1,6,8,0,4,0,9,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84128 : Forces 14 118 13 [1,6,8,12,4,0,9,11,10,0,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step84129 : Forces 14 118 13 [1,6,8,0,4,12,9,11,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step131497 : Forces 14 118 14 [1,6,8,0,4,0,9,11,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131498 : Forces 14 118 14 [1,6,8,13,4,0,9,11,10,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step131499 : Forces 14 118 14 [1,6,8,0,4,13,9,11,10,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131500 : Forces 14 118 14 [1,6,8,0,4,0,9,11,10,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84130 : Forces 14 118 13 [1,6,8,0,4,0,9,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step131497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131498⟩, True.intro⟩, step131499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84131 : Forces 14 118 13 [1,6,8,0,4,0,9,11,10,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45611 : Forces 14 118 12 [1,6,8,0,4,0,9,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84128⟩, True.intro⟩, step84129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84130⟩, step84131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84132 : Forces 14 118 13 [1,6,8,0,4,0,9,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84133 : Forces 14 118 13 [1,6,8,12,4,0,9,0,10,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step84134 : Forces 14 118 13 [1,6,8,0,4,12,9,0,10,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step84135 : Forces 14 118 13 [1,6,8,0,4,0,9,12,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84136 : Forces 14 118 13 [1,6,8,0,4,0,9,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45612 : Forces 14 118 12 [1,6,8,0,4,0,9,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84133⟩, True.intro⟩, step84134⟩, True.intro⟩, step84135⟩, True.intro⟩, True.intro⟩, step84136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45613 : Forces 14 118 12 [1,6,8,0,4,0,9,0,10,0,11,2,3] [] Required := by
  refine priced 9999 [(333,p 0x1b35492a520e44831468a41852082902),(667,p 0x1b2949264a0e44731468a41852082902),(333,p 0xa528990838d18c5162106),(3000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step24632 : Forces 14 118 11 [1,6,8,0,4,0,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45609⟩, True.intro⟩, step45610⟩, True.intro⟩, step45611⟩, True.intro⟩, step45612⟩, step45613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45614 : Forces 14 118 12 [1,6,8,0,4,0,9,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step45615 : Forces 14 118 12 [1,6,8,11,4,0,9,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step45616 : Forces 14 118 12 [1,6,8,0,4,11,9,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84137 : Forces 14 118 13 [1,6,8,0,4,0,9,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84138 : Forces 14 118 13 [1,6,8,12,4,0,9,11,0,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step131501 : Forces 14 118 14 [1,6,8,0,4,12,9,11,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131502 : Forces 14 118 14 [1,6,8,13,4,12,9,11,0,10,0,2,3] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step184799 : Forces 14 118 18 [1,6,8,0,4,12,9,11,13,10,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184800 : Forces 14 118 18 [1,6,8,17,4,12,9,11,13,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step184801 : Forces 14 118 18 [1,6,8,0,4,12,9,11,13,10,17,2,3] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step180512 : Forces 14 118 17 [1,6,8,0,4,12,9,11,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step184799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173402 : Forces 14 118 16 [1,6,8,0,4,12,9,11,13,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180512
  decide +kernel

theorem step160046 : Forces 14 118 15 [1,6,8,0,4,12,9,11,13,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173402
  decide +kernel

theorem step131503 : Forces 14 118 14 [1,6,8,0,4,12,9,11,13,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160046
  decide +kernel

theorem step131504 : Forces 14 118 14 [1,6,8,0,4,12,9,11,0,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84139 : Forces 14 118 13 [1,6,8,0,4,12,9,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131503⟩, True.intro⟩, step131504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131505 : Forces 14 118 14 [1,6,8,0,4,0,9,11,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131506 : Forces 14 118 14 [1,6,8,13,4,0,9,11,12,10,0,2,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step131507 : Forces 14 118 14 [1,6,8,0,4,13,9,11,12,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131508 : Forces 14 118 14 [1,6,8,0,4,0,9,11,12,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84140 : Forces 14 118 13 [1,6,8,0,4,0,9,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step131505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131506⟩, True.intro⟩, step131507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84141 : Forces 14 118 13 [1,6,8,0,4,0,9,11,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45617 : Forces 14 118 12 [1,6,8,0,4,0,9,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84138⟩, True.intro⟩, step84139⟩, True.intro⟩, True.intro⟩, step84140⟩, True.intro⟩, step84141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84142 : Forces 14 118 13 [1,6,8,0,4,0,9,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84143 : Forces 14 118 13 [1,6,8,12,4,0,9,0,11,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step84144 : Forces 14 118 13 [1,6,8,0,4,12,9,0,11,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step84145 : Forces 14 118 13 [1,6,8,0,4,0,9,12,11,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84146 : Forces 14 118 13 [1,6,8,0,4,0,9,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45618 : Forces 14 118 12 [1,6,8,0,4,0,9,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84143⟩, True.intro⟩, step84144⟩, True.intro⟩, step84145⟩, True.intro⟩, True.intro⟩, step84146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45619 : Forces 14 118 12 [1,6,8,0,4,0,9,0,0,10,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838f18c5162106)] ?_
  decide +kernel

theorem step24633 : Forces 14 118 11 [1,6,8,0,4,0,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45615⟩, True.intro⟩, step45616⟩, True.intro⟩, step45617⟩, step45618⟩, True.intro⟩, step45619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24634 : Forces 14 118 11 [1,6,8,0,4,0,9,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13130 : Forces 14 118 10 [1,6,8,0,4,0,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24629⟩, True.intro⟩, step24630⟩, True.intro⟩, step24631⟩, step24632⟩, step24633⟩, step24634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24635 : Forces 14 118 11 [1,6,8,0,4,0,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24636 : Forces 14 118 11 [1,6,8,10,4,0,0,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step24637 : Forces 14 118 11 [1,6,8,0,4,10,0,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step45620 : Forces 14 118 12 [1,6,8,0,4,0,10,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step45621 : Forces 14 118 12 [1,6,8,11,4,0,10,9,0,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step45622 : Forces 14 118 12 [1,6,8,0,4,11,10,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84147 : Forces 14 118 13 [1,6,8,0,4,0,10,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84148 : Forces 14 118 13 [1,6,8,12,4,0,10,9,11,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step131509 : Forces 14 118 14 [1,6,8,0,4,12,10,9,11,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step131510 : Forces 14 118 14 [1,6,8,13,4,12,10,9,11,0,0,2,3] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step184802 : Forces 14 118 18 [1,6,8,0,4,12,10,9,11,13,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184803 : Forces 14 118 18 [1,6,8,17,4,12,10,9,11,13,0,2,3] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step184804 : Forces 14 118 18 [1,6,8,0,4,12,10,9,11,13,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180513 : Forces 14 118 17 [1,6,8,0,4,12,10,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step184802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173403 : Forces 14 118 16 [1,6,8,0,4,12,10,9,11,13,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180513
  decide +kernel

theorem step160047 : Forces 14 118 15 [1,6,8,0,4,12,10,9,11,13,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173403
  decide +kernel

theorem step131511 : Forces 14 118 14 [1,6,8,0,4,12,10,9,11,13,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160047
  decide +kernel

theorem step131512 : Forces 14 118 14 [1,6,8,0,4,12,10,9,11,0,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84149 : Forces 14 118 13 [1,6,8,0,4,12,10,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step131509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131511⟩, step131512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131513 : Forces 14 118 14 [1,6,8,0,4,0,10,9,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131514 : Forces 14 118 14 [1,6,8,13,4,0,10,9,11,12,0,2,3] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step131515 : Forces 14 118 14 [1,6,8,0,4,13,10,9,11,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131516 : Forces 14 118 14 [1,6,8,0,4,0,10,9,11,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84150 : Forces 14 118 13 [1,6,8,0,4,0,10,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131514⟩, True.intro⟩, step131515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84151 : Forces 14 118 13 [1,6,8,0,4,0,10,9,11,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45623 : Forces 14 118 12 [1,6,8,0,4,0,10,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84148⟩, True.intro⟩, step84149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84150⟩, step84151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84152 : Forces 14 118 13 [1,6,8,0,4,0,10,9,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84153 : Forces 14 118 13 [1,6,8,12,4,0,10,9,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131517 : Forces 14 118 14 [1,6,8,0,4,12,10,9,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131518 : Forces 14 118 14 [1,6,8,13,4,12,10,9,0,11,0,2,3] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step131519 : Forces 14 118 14 [1,6,8,0,4,12,10,9,13,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step131520 : Forces 14 118 14 [1,6,8,0,4,12,10,9,0,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84154 : Forces 14 118 13 [1,6,8,0,4,12,10,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step131517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131519⟩, True.intro⟩, step131520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131521 : Forces 14 118 14 [1,6,8,0,4,0,10,9,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131522 : Forces 14 118 14 [1,6,8,13,4,0,10,9,12,11,0,2,3] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step131523 : Forces 14 118 14 [1,6,8,0,4,13,10,9,12,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131524 : Forces 14 118 14 [1,6,8,0,4,0,10,9,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84155 : Forces 14 118 13 [1,6,8,0,4,0,10,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131522⟩, True.intro⟩, step131523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84156 : Forces 14 118 13 [1,6,8,0,4,0,10,9,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45624 : Forces 14 118 12 [1,6,8,0,4,0,10,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84153⟩, True.intro⟩, step84154⟩, True.intro⟩, True.intro⟩, step84155⟩, True.intro⟩, step84156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45625 : Forces 14 118 12 [1,6,8,0,4,0,10,9,0,0,11,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1b6ca4a0524e44831468a41852082902),(2000,p 0x2a4a523463142908),(1333,p 0x5494a4318c)] ?_
  decide +kernel

theorem step24638 : Forces 14 118 11 [1,6,8,0,4,0,10,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45621⟩, True.intro⟩, step45622⟩, True.intro⟩, True.intro⟩, step45623⟩, step45624⟩, step45625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45626 : Forces 14 118 12 [1,6,8,0,4,0,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step45627 : Forces 14 118 12 [1,6,8,11,4,0,0,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step45628 : Forces 14 118 12 [1,6,8,0,4,11,0,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84157 : Forces 14 118 13 [1,6,8,0,4,0,11,9,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84158 : Forces 14 118 13 [1,6,8,12,4,0,11,9,10,0,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step131525 : Forces 14 118 14 [1,6,8,0,4,12,11,9,10,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step131526 : Forces 14 118 14 [1,6,8,13,4,12,11,9,10,0,0,2,3] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step131527 : Forces 14 118 14 [1,6,8,0,4,12,11,9,10,13,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131528 : Forces 14 118 14 [1,6,8,0,4,12,11,9,10,0,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84159 : Forces 14 118 13 [1,6,8,0,4,12,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step131525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131527⟩, step131528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131529 : Forces 14 118 14 [1,6,8,0,4,0,11,9,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131530 : Forces 14 118 14 [1,6,8,13,4,0,11,9,10,12,0,2,3] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step180514 : Forces 14 118 17 [1,6,8,0,4,13,11,9,10,12,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180515 : Forces 14 118 17 [1,6,8,16,4,13,11,9,10,12,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180516 : Forces 14 118 17 [1,6,8,0,4,13,11,9,10,12,16,2,3] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step173404 : Forces 14 118 16 [1,6,8,0,4,13,11,9,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step180514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160048 : Forces 14 118 15 [1,6,8,0,4,13,11,9,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173404
  decide +kernel

theorem step131531 : Forces 14 118 14 [1,6,8,0,4,13,11,9,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160048
  decide +kernel

theorem step131532 : Forces 14 118 14 [1,6,8,0,4,0,11,9,10,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84160 : Forces 14 118 13 [1,6,8,0,4,0,11,9,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step131529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131530⟩, True.intro⟩, step131531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84161 : Forces 14 118 13 [1,6,8,0,4,0,11,9,10,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45629 : Forces 14 118 12 [1,6,8,0,4,0,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84158⟩, True.intro⟩, step84159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84160⟩, step84161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84162 : Forces 14 118 13 [1,6,8,0,4,0,0,9,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84163 : Forces 14 118 13 [1,6,8,12,4,0,0,9,10,11,0,2,3] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step131533 : Forces 14 118 14 [1,6,8,0,4,12,0,9,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131534 : Forces 14 118 14 [1,6,8,13,4,12,0,9,10,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step184805 : Forces 14 118 18 [1,6,8,0,4,12,13,9,10,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184806 : Forces 14 118 18 [1,6,8,17,4,12,13,9,10,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step184807 : Forces 14 118 18 [1,6,8,0,4,12,13,9,10,11,17,2,3] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step180517 : Forces 14 118 17 [1,6,8,0,4,12,13,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step184805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173405 : Forces 14 118 16 [1,6,8,0,4,12,13,9,10,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180517
  decide +kernel

theorem step160049 : Forces 14 118 15 [1,6,8,0,4,12,13,9,10,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173405
  decide +kernel

theorem step131535 : Forces 14 118 14 [1,6,8,0,4,12,13,9,10,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160049
  decide +kernel

theorem step131536 : Forces 14 118 14 [1,6,8,0,4,12,0,9,10,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84164 : Forces 14 118 13 [1,6,8,0,4,12,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step131533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131534⟩, True.intro⟩, True.intro⟩, step131535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84165 : Forces 14 118 13 [1,6,8,0,4,0,12,9,10,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84166 : Forces 14 118 13 [1,6,8,0,4,0,0,9,10,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45630 : Forces 14 118 12 [1,6,8,0,4,0,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84163⟩, True.intro⟩, step84164⟩, step84165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45631 : Forces 14 118 12 [1,6,8,0,4,0,0,9,10,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x32529244d18c5162106),(1,p 0x529444d18c5162106),(1,p 0x14a5113463142908),(2,p 0x294a1e318c)] ?_
  decide +kernel

theorem step24639 : Forces 14 118 11 [1,6,8,0,4,0,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45627⟩, True.intro⟩, step45628⟩, step45629⟩, True.intro⟩, True.intro⟩, step45630⟩, step45631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45632 : Forces 14 118 12 [1,6,8,0,4,0,0,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45633 : Forces 14 118 12 [1,6,8,11,4,0,0,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step45634 : Forces 14 118 12 [1,6,8,0,4,11,0,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84167 : Forces 14 118 13 [1,6,8,0,4,0,11,9,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84168 : Forces 14 118 13 [1,6,8,12,4,0,11,9,0,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step131537 : Forces 14 118 14 [1,6,8,0,4,12,11,9,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131538 : Forces 14 118 14 [1,6,8,13,4,12,11,9,0,10,0,2,3] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step131539 : Forces 14 118 14 [1,6,8,0,4,12,11,9,13,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131540 : Forces 14 118 14 [1,6,8,0,4,12,11,9,0,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84169 : Forces 14 118 13 [1,6,8,0,4,12,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131539⟩, True.intro⟩, step131540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131541 : Forces 14 118 14 [1,6,8,0,4,0,11,9,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131542 : Forces 14 118 14 [1,6,8,13,4,0,11,9,12,10,0,2,3] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step180518 : Forces 14 118 17 [1,6,8,0,4,13,11,9,12,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180519 : Forces 14 118 17 [1,6,8,16,4,13,11,9,12,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180520 : Forces 14 118 17 [1,6,8,0,4,13,11,9,12,10,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173406 : Forces 14 118 16 [1,6,8,0,4,13,11,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step180518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160050 : Forces 14 118 15 [1,6,8,0,4,13,11,9,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173406
  decide +kernel

theorem step131543 : Forces 14 118 14 [1,6,8,0,4,13,11,9,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160050
  decide +kernel

theorem step131544 : Forces 14 118 14 [1,6,8,0,4,0,11,9,12,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84170 : Forces 14 118 13 [1,6,8,0,4,0,11,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step131541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131542⟩, True.intro⟩, step131543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84171 : Forces 14 118 13 [1,6,8,0,4,0,11,9,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45635 : Forces 14 118 12 [1,6,8,0,4,0,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84168⟩, True.intro⟩, step84169⟩, True.intro⟩, True.intro⟩, step84170⟩, True.intro⟩, step84171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84172 : Forces 14 118 13 [1,6,8,0,4,0,0,9,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84173 : Forces 14 118 13 [1,6,8,12,4,0,0,9,11,10,0,2,3] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step131545 : Forces 14 118 14 [1,6,8,0,4,12,0,9,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131546 : Forces 14 118 14 [1,6,8,13,4,12,0,9,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step184808 : Forces 14 118 18 [1,6,8,0,4,12,13,9,11,10,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184809 : Forces 14 118 18 [1,6,8,17,4,12,13,9,11,10,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step184810 : Forces 14 118 18 [1,6,8,0,4,12,13,9,11,10,17,2,3] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step180521 : Forces 14 118 17 [1,6,8,0,4,12,13,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step184808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173407 : Forces 14 118 16 [1,6,8,0,4,12,13,9,11,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180521
  decide +kernel

theorem step160051 : Forces 14 118 15 [1,6,8,0,4,12,13,9,11,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173407
  decide +kernel

theorem step131547 : Forces 14 118 14 [1,6,8,0,4,12,13,9,11,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160051
  decide +kernel

theorem step131548 : Forces 14 118 14 [1,6,8,0,4,12,0,9,11,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84174 : Forces 14 118 13 [1,6,8,0,4,12,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step131545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131546⟩, True.intro⟩, True.intro⟩, step131547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84175 : Forces 14 118 13 [1,6,8,0,4,0,12,9,11,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84176 : Forces 14 118 13 [1,6,8,0,4,0,0,9,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45636 : Forces 14 118 12 [1,6,8,0,4,0,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84173⟩, True.intro⟩, step84174⟩, step84175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45637 : Forces 14 118 12 [1,6,8,0,4,0,0,9,0,10,11,2,3] [] Required := by
  refine priced 10001 [(1429,p 0x2a4a5044f18c5162106),(1428,p 0xa9294113463142908),(1429,p 0x1294913463142908)] ?_
  decide +kernel

theorem step24640 : Forces 14 118 11 [1,6,8,0,4,0,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45633⟩, True.intro⟩, step45634⟩, step45635⟩, True.intro⟩, step45636⟩, True.intro⟩, step45637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24641 : Forces 14 118 11 [1,6,8,0,4,0,0,9,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13131 : Forces 14 118 10 [1,6,8,0,4,0,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24636⟩, True.intro⟩, step24637⟩, step24638⟩, True.intro⟩, step24639⟩, step24640⟩, step24641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24642 : Forces 14 118 11 [1,6,8,0,4,0,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step24643 : Forces 14 118 11 [1,6,8,10,4,0,0,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step24644 : Forces 14 118 11 [1,6,8,0,4,10,0,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step45638 : Forces 14 118 12 [1,6,8,0,4,0,10,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45639 : Forces 14 118 12 [1,6,8,11,4,0,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step45640 : Forces 14 118 12 [1,6,8,0,4,11,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84177 : Forces 14 118 13 [1,6,8,0,4,0,10,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84178 : Forces 14 118 13 [1,6,8,12,4,0,10,11,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step131549 : Forces 14 118 14 [1,6,8,0,4,12,10,11,9,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step131550 : Forces 14 118 14 [1,6,8,13,4,12,10,11,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step131551 : Forces 14 118 14 [1,6,8,0,4,12,10,11,9,13,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131552 : Forces 14 118 14 [1,6,8,0,4,12,10,11,9,0,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84179 : Forces 14 118 13 [1,6,8,0,4,12,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step131549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131551⟩, step131552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84180 : Forces 14 118 13 [1,6,8,0,4,0,10,11,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84181 : Forces 14 118 13 [1,6,8,0,4,0,10,11,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45641 : Forces 14 118 12 [1,6,8,0,4,0,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84178⟩, True.intro⟩, step84179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84180⟩, step84181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84182 : Forces 14 118 13 [1,6,8,0,4,0,10,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84183 : Forces 14 118 13 [1,6,8,12,4,0,10,0,9,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step131553 : Forces 14 118 14 [1,6,8,0,4,12,10,0,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131554 : Forces 14 118 14 [1,6,8,13,4,12,10,0,9,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step131555 : Forces 14 118 14 [1,6,8,0,4,12,10,13,9,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step131556 : Forces 14 118 14 [1,6,8,0,4,12,10,0,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84184 : Forces 14 118 13 [1,6,8,0,4,12,10,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step131553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131555⟩, True.intro⟩, True.intro⟩, step131556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131557 : Forces 14 118 14 [1,6,8,0,4,0,10,12,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131558 : Forces 14 118 14 [1,6,8,13,4,0,10,12,9,11,0,2,3] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step180522 : Forces 14 118 17 [1,6,8,0,4,13,10,12,9,11,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180523 : Forces 14 118 17 [1,6,8,16,4,13,10,12,9,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step180524 : Forces 14 118 17 [1,6,8,0,4,13,10,12,9,11,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173408 : Forces 14 118 16 [1,6,8,0,4,13,10,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step180522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160052 : Forces 14 118 15 [1,6,8,0,4,13,10,12,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173408
  decide +kernel

theorem step131559 : Forces 14 118 14 [1,6,8,0,4,13,10,12,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160052
  decide +kernel

theorem step131560 : Forces 14 118 14 [1,6,8,0,4,0,10,12,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84185 : Forces 14 118 13 [1,6,8,0,4,0,10,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step131557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131558⟩, True.intro⟩, step131559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84186 : Forces 14 118 13 [1,6,8,0,4,0,10,0,9,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45642 : Forces 14 118 12 [1,6,8,0,4,0,10,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step84182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84183⟩, True.intro⟩, step84184⟩, True.intro⟩, step84185⟩, True.intro⟩, True.intro⟩, step84186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45643 : Forces 14 118 12 [1,6,8,0,4,0,10,0,9,0,11,2,3] [] Required := by
  refine priced 9999 [(333,p 0x1b35492a520e44831468a41852082902),(667,p 0x1b2949264a0e44731468a41852082902),(333,p 0xa528990838d18c5162106),(3000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step24645 : Forces 14 118 11 [1,6,8,0,4,0,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45639⟩, True.intro⟩, step45640⟩, True.intro⟩, step45641⟩, True.intro⟩, step45642⟩, step45643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45644 : Forces 14 118 12 [1,6,8,0,4,0,0,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step45645 : Forces 14 118 12 [1,6,8,11,4,0,0,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step45646 : Forces 14 118 12 [1,6,8,0,4,11,0,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84187 : Forces 14 118 13 [1,6,8,0,4,0,11,10,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84188 : Forces 14 118 13 [1,6,8,12,4,0,11,10,9,0,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step131561 : Forces 14 118 14 [1,6,8,0,4,12,11,10,9,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step131562 : Forces 14 118 14 [1,6,8,13,4,12,11,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step184811 : Forces 14 118 18 [1,6,8,0,4,12,11,10,9,13,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184812 : Forces 14 118 18 [1,6,8,17,4,12,11,10,9,13,0,2,3] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step184813 : Forces 14 118 18 [1,6,8,0,4,12,11,10,9,13,17,2,3] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step180525 : Forces 14 118 17 [1,6,8,0,4,12,11,10,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step184811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173409 : Forces 14 118 16 [1,6,8,0,4,12,11,10,9,13,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180525
  decide +kernel

theorem step160053 : Forces 14 118 15 [1,6,8,0,4,12,11,10,9,13,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173409
  decide +kernel

theorem step131563 : Forces 14 118 14 [1,6,8,0,4,12,11,10,9,13,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160053
  decide +kernel

theorem step131564 : Forces 14 118 14 [1,6,8,0,4,12,11,10,9,0,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84189 : Forces 14 118 13 [1,6,8,0,4,12,11,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step131561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131563⟩, step131564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84190 : Forces 14 118 13 [1,6,8,0,4,0,11,10,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84191 : Forces 14 118 13 [1,6,8,0,4,0,11,10,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45647 : Forces 14 118 12 [1,6,8,0,4,0,11,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84188⟩, True.intro⟩, step84189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84190⟩, step84191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84192 : Forces 14 118 13 [1,6,8,0,4,0,0,10,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84193 : Forces 14 118 13 [1,6,8,12,4,0,0,10,9,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step131565 : Forces 14 118 14 [1,6,8,0,4,12,0,10,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131566 : Forces 14 118 14 [1,6,8,13,4,12,0,10,9,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step184814 : Forces 14 118 18 [1,6,8,0,4,12,13,10,9,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184815 : Forces 14 118 18 [1,6,8,17,4,12,13,10,9,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step184816 : Forces 14 118 18 [1,6,8,0,4,12,13,10,9,11,17,2,3] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step180526 : Forces 14 118 17 [1,6,8,0,4,12,13,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step184814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173410 : Forces 14 118 16 [1,6,8,0,4,12,13,10,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180526
  decide +kernel

theorem step160054 : Forces 14 118 15 [1,6,8,0,4,12,13,10,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173410
  decide +kernel

theorem step131567 : Forces 14 118 14 [1,6,8,0,4,12,13,10,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160054
  decide +kernel

theorem step131568 : Forces 14 118 14 [1,6,8,0,4,12,0,10,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84194 : Forces 14 118 13 [1,6,8,0,4,12,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step131565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131566⟩, True.intro⟩, True.intro⟩, step131567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131569 : Forces 14 118 14 [1,6,8,0,4,0,12,10,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131570 : Forces 14 118 14 [1,6,8,13,4,0,12,10,9,11,0,2,3] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step180527 : Forces 14 118 17 [1,6,8,0,4,13,12,10,9,11,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180528 : Forces 14 118 17 [1,6,8,16,4,13,12,10,9,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step180529 : Forces 14 118 17 [1,6,8,0,4,13,12,10,9,11,16,2,3] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step173411 : Forces 14 118 16 [1,6,8,0,4,13,12,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step180527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160055 : Forces 14 118 15 [1,6,8,0,4,13,12,10,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173411
  decide +kernel

theorem step131571 : Forces 14 118 14 [1,6,8,0,4,13,12,10,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160055
  decide +kernel

theorem step131572 : Forces 14 118 14 [1,6,8,0,4,0,12,10,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84195 : Forces 14 118 13 [1,6,8,0,4,0,12,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step131569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131570⟩, True.intro⟩, step131571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84196 : Forces 14 118 13 [1,6,8,0,4,0,0,10,9,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45648 : Forces 14 118 12 [1,6,8,0,4,0,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step84192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84193⟩, True.intro⟩, step84194⟩, step84195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45649 : Forces 14 118 12 [1,6,8,0,4,0,0,10,9,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x32529244d18c5162106),(1,p 0x529444d18c5162106),(1,p 0x14a5113463142908),(2,p 0x294a1e318c)] ?_
  decide +kernel

theorem step24646 : Forces 14 118 11 [1,6,8,0,4,0,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45645⟩, True.intro⟩, step45646⟩, step45647⟩, True.intro⟩, True.intro⟩, step45648⟩, step45649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45650 : Forces 14 118 12 [1,6,8,0,4,0,0,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step45651 : Forces 14 118 12 [1,6,8,11,4,0,0,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step45652 : Forces 14 118 12 [1,6,8,0,4,11,0,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84197 : Forces 14 118 13 [1,6,8,0,4,0,11,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84198 : Forces 14 118 13 [1,6,8,12,4,0,11,0,9,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step131573 : Forces 14 118 14 [1,6,8,0,4,12,11,0,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131574 : Forces 14 118 14 [1,6,8,13,4,12,11,0,9,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step184817 : Forces 14 118 18 [1,6,8,0,4,12,11,13,9,10,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184818 : Forces 14 118 18 [1,6,8,17,4,12,11,13,9,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step184819 : Forces 14 118 18 [1,6,8,0,4,12,11,13,9,10,17,2,3] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step180530 : Forces 14 118 17 [1,6,8,0,4,12,11,13,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step184817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173412 : Forces 14 118 16 [1,6,8,0,4,12,11,13,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180530
  decide +kernel

theorem step160056 : Forces 14 118 15 [1,6,8,0,4,12,11,13,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173412
  decide +kernel

theorem step131575 : Forces 14 118 14 [1,6,8,0,4,12,11,13,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160056
  decide +kernel

theorem step131576 : Forces 14 118 14 [1,6,8,0,4,12,11,0,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84199 : Forces 14 118 13 [1,6,8,0,4,12,11,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step131573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131575⟩, True.intro⟩, True.intro⟩, step131576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131577 : Forces 14 118 14 [1,6,8,0,4,0,11,12,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131578 : Forces 14 118 14 [1,6,8,13,4,0,11,12,9,10,0,2,3] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step180531 : Forces 14 118 17 [1,6,8,0,4,13,11,12,9,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180532 : Forces 14 118 17 [1,6,8,16,4,13,11,12,9,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180533 : Forces 14 118 17 [1,6,8,0,4,13,11,12,9,10,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173413 : Forces 14 118 16 [1,6,8,0,4,13,11,12,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step180531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160057 : Forces 14 118 15 [1,6,8,0,4,13,11,12,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173413
  decide +kernel

theorem step131579 : Forces 14 118 14 [1,6,8,0,4,13,11,12,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160057
  decide +kernel

theorem step131580 : Forces 14 118 14 [1,6,8,0,4,0,11,12,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84200 : Forces 14 118 13 [1,6,8,0,4,0,11,12,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step131577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131578⟩, True.intro⟩, step131579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84201 : Forces 14 118 13 [1,6,8,0,4,0,11,0,9,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45653 : Forces 14 118 12 [1,6,8,0,4,0,11,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step84197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84198⟩, True.intro⟩, step84199⟩, True.intro⟩, step84200⟩, True.intro⟩, True.intro⟩, step84201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84202 : Forces 14 118 13 [1,6,8,0,4,0,0,11,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84203 : Forces 14 118 13 [1,6,8,12,4,0,0,11,9,10,0,2,3] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step131581 : Forces 14 118 14 [1,6,8,0,4,12,0,11,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131582 : Forces 14 118 14 [1,6,8,13,4,12,0,11,9,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step184820 : Forces 14 118 18 [1,6,8,0,4,12,13,11,9,10,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184821 : Forces 14 118 18 [1,6,8,17,4,12,13,11,9,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step184822 : Forces 14 118 18 [1,6,8,0,4,12,13,11,9,10,17,2,3] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step180534 : Forces 14 118 17 [1,6,8,0,4,12,13,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step184820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173414 : Forces 14 118 16 [1,6,8,0,4,12,13,11,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180534
  decide +kernel

theorem step160058 : Forces 14 118 15 [1,6,8,0,4,12,13,11,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173414
  decide +kernel

theorem step131583 : Forces 14 118 14 [1,6,8,0,4,12,13,11,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160058
  decide +kernel

theorem step131584 : Forces 14 118 14 [1,6,8,0,4,12,0,11,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84204 : Forces 14 118 13 [1,6,8,0,4,12,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step131581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131582⟩, True.intro⟩, True.intro⟩, step131583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131585 : Forces 14 118 14 [1,6,8,0,4,0,12,11,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131586 : Forces 14 118 14 [1,6,8,13,4,0,12,11,9,10,0,2,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step180535 : Forces 14 118 17 [1,6,8,0,4,13,12,11,9,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180536 : Forces 14 118 17 [1,6,8,16,4,13,12,11,9,10,0,2,3] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step180537 : Forces 14 118 17 [1,6,8,0,4,13,12,11,9,10,16,2,3] [] Required := by
  refine collision 4 8 8 13 40 ?_
  decide +kernel

theorem step173415 : Forces 14 118 16 [1,6,8,0,4,13,12,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step180535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160059 : Forces 14 118 15 [1,6,8,0,4,13,12,11,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173415
  decide +kernel

theorem step131587 : Forces 14 118 14 [1,6,8,0,4,13,12,11,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160059
  decide +kernel

theorem step131588 : Forces 14 118 14 [1,6,8,0,4,0,12,11,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84205 : Forces 14 118 13 [1,6,8,0,4,0,12,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step131585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131586⟩, True.intro⟩, step131587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84206 : Forces 14 118 13 [1,6,8,0,4,0,0,11,9,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45654 : Forces 14 118 12 [1,6,8,0,4,0,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step84202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84203⟩, True.intro⟩, step84204⟩, step84205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45655 : Forces 14 118 12 [1,6,8,0,4,0,0,0,9,10,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d54c831478c41852082902),(2,p 0x55344731468841842082102),(2,p 0x4d13c63142108)] ?_
  decide +kernel

theorem step24647 : Forces 14 118 11 [1,6,8,0,4,0,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step45650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45651⟩, True.intro⟩, step45652⟩, step45653⟩, step45654⟩, True.intro⟩, True.intro⟩, step45655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24648 : Forces 14 118 11 [1,6,8,0,4,0,0,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13132 : Forces 14 118 10 [1,6,8,0,4,0,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24643⟩, True.intro⟩, step24644⟩, step24645⟩, step24646⟩, True.intro⟩, step24647⟩, step24648⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
