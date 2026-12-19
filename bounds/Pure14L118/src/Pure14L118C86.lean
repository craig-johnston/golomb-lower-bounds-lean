import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24649 : Forces 14 118 11 [1,6,8,0,4,0,0,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step24650 : Forces 14 118 11 [1,6,8,10,4,0,0,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step24651 : Forces 14 118 11 [1,6,8,0,4,10,0,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step45656 : Forces 14 118 12 [1,6,8,0,4,0,10,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step45657 : Forces 14 118 12 [1,6,8,11,4,0,10,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step45658 : Forces 14 118 12 [1,6,8,0,4,11,10,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84207 : Forces 14 118 13 [1,6,8,0,4,0,10,11,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84208 : Forces 14 118 13 [1,6,8,12,4,0,10,11,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131589 : Forces 14 118 14 [1,6,8,0,4,12,10,11,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131590 : Forces 14 118 14 [1,6,8,13,4,12,10,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step131591 : Forces 14 118 14 [1,6,8,0,4,12,10,11,13,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131592 : Forces 14 118 14 [1,6,8,0,4,12,10,11,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84209 : Forces 14 118 13 [1,6,8,0,4,12,10,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131591⟩, True.intro⟩, step131592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84210 : Forces 14 118 13 [1,6,8,0,4,0,10,11,12,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84211 : Forces 14 118 13 [1,6,8,0,4,0,10,11,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45659 : Forces 14 118 12 [1,6,8,0,4,0,10,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84208⟩, True.intro⟩, step84209⟩, True.intro⟩, True.intro⟩, step84210⟩, True.intro⟩, step84211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84212 : Forces 14 118 13 [1,6,8,0,4,0,10,0,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84213 : Forces 14 118 13 [1,6,8,12,4,0,10,0,11,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step131593 : Forces 14 118 14 [1,6,8,0,4,12,10,0,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131594 : Forces 14 118 14 [1,6,8,13,4,12,10,0,11,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step184823 : Forces 14 118 18 [1,6,8,0,4,12,10,13,11,9,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184824 : Forces 14 118 18 [1,6,8,17,4,12,10,13,11,9,0,2,3] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step184825 : Forces 14 118 18 [1,6,8,0,4,12,10,13,11,9,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180538 : Forces 14 118 17 [1,6,8,0,4,12,10,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step184823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173416 : Forces 14 118 16 [1,6,8,0,4,12,10,13,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180538
  decide +kernel

theorem step160060 : Forces 14 118 15 [1,6,8,0,4,12,10,13,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173416
  decide +kernel

theorem step131595 : Forces 14 118 14 [1,6,8,0,4,12,10,13,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160060
  decide +kernel

theorem step131596 : Forces 14 118 14 [1,6,8,0,4,12,10,0,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84214 : Forces 14 118 13 [1,6,8,0,4,12,10,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step131593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131595⟩, True.intro⟩, True.intro⟩, step131596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131597 : Forces 14 118 14 [1,6,8,0,4,0,10,12,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131598 : Forces 14 118 14 [1,6,8,13,4,0,10,12,11,9,0,2,3] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step131599 : Forces 14 118 14 [1,6,8,0,4,13,10,12,11,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step131600 : Forces 14 118 14 [1,6,8,0,4,0,10,12,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84215 : Forces 14 118 13 [1,6,8,0,4,0,10,12,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step131597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131598⟩, True.intro⟩, step131599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84216 : Forces 14 118 13 [1,6,8,0,4,0,10,0,11,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45660 : Forces 14 118 12 [1,6,8,0,4,0,10,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step84212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84213⟩, True.intro⟩, step84214⟩, True.intro⟩, step84215⟩, True.intro⟩, True.intro⟩, step84216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45661 : Forces 14 118 12 [1,6,8,0,4,0,10,0,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838f18c5162106)] ?_
  decide +kernel

theorem step24652 : Forces 14 118 11 [1,6,8,0,4,0,10,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45657⟩, True.intro⟩, step45658⟩, True.intro⟩, step45659⟩, step45660⟩, True.intro⟩, step45661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45662 : Forces 14 118 12 [1,6,8,0,4,0,0,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45663 : Forces 14 118 12 [1,6,8,11,4,0,0,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step45664 : Forces 14 118 12 [1,6,8,0,4,11,0,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84217 : Forces 14 118 13 [1,6,8,0,4,0,11,10,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84218 : Forces 14 118 13 [1,6,8,12,4,0,11,10,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131601 : Forces 14 118 14 [1,6,8,0,4,12,11,10,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131602 : Forces 14 118 14 [1,6,8,13,4,12,11,10,0,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step131603 : Forces 14 118 14 [1,6,8,0,4,12,11,10,13,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step131604 : Forces 14 118 14 [1,6,8,0,4,12,11,10,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84219 : Forces 14 118 13 [1,6,8,0,4,12,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131603⟩, True.intro⟩, step131604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84220 : Forces 14 118 13 [1,6,8,0,4,0,11,10,12,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84221 : Forces 14 118 13 [1,6,8,0,4,0,11,10,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45665 : Forces 14 118 12 [1,6,8,0,4,0,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84218⟩, True.intro⟩, step84219⟩, True.intro⟩, True.intro⟩, step84220⟩, True.intro⟩, step84221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84222 : Forces 14 118 13 [1,6,8,0,4,0,0,10,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84223 : Forces 14 118 13 [1,6,8,12,4,0,0,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step131605 : Forces 14 118 14 [1,6,8,0,4,12,0,10,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131606 : Forces 14 118 14 [1,6,8,13,4,12,0,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step184826 : Forces 14 118 18 [1,6,8,0,4,12,13,10,11,9,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184827 : Forces 14 118 18 [1,6,8,17,4,12,13,10,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step184828 : Forces 14 118 18 [1,6,8,0,4,12,13,10,11,9,17,2,3] [] Required := by
  refine collision 4 8 8 12 39 ?_
  decide +kernel

theorem step180539 : Forces 14 118 17 [1,6,8,0,4,12,13,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step184826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173417 : Forces 14 118 16 [1,6,8,0,4,12,13,10,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180539
  decide +kernel

theorem step160061 : Forces 14 118 15 [1,6,8,0,4,12,13,10,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173417
  decide +kernel

theorem step131607 : Forces 14 118 14 [1,6,8,0,4,12,13,10,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160061
  decide +kernel

theorem step131608 : Forces 14 118 14 [1,6,8,0,4,12,0,10,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84224 : Forces 14 118 13 [1,6,8,0,4,12,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step131605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131606⟩, True.intro⟩, True.intro⟩, step131607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131609 : Forces 14 118 14 [1,6,8,0,4,0,12,10,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131610 : Forces 14 118 14 [1,6,8,13,4,0,12,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180540 : Forces 14 118 17 [1,6,8,0,4,13,12,10,11,9,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180541 : Forces 14 118 17 [1,6,8,16,4,13,12,10,11,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step180542 : Forces 14 118 17 [1,6,8,0,4,13,12,10,11,9,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173418 : Forces 14 118 16 [1,6,8,0,4,13,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step180540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160062 : Forces 14 118 15 [1,6,8,0,4,13,12,10,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173418
  decide +kernel

theorem step131611 : Forces 14 118 14 [1,6,8,0,4,13,12,10,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160062
  decide +kernel

theorem step131612 : Forces 14 118 14 [1,6,8,0,4,0,12,10,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84225 : Forces 14 118 13 [1,6,8,0,4,0,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step131609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131610⟩, True.intro⟩, step131611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84226 : Forces 14 118 13 [1,6,8,0,4,0,0,10,11,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45666 : Forces 14 118 12 [1,6,8,0,4,0,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step84222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84223⟩, True.intro⟩, step84224⟩, step84225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45667 : Forces 14 118 12 [1,6,8,0,4,0,0,10,0,9,11,2,3] [] Required := by
  refine priced 10001 [(1429,p 0x2a4a5044f18c5162106),(1428,p 0xa9294113463142908),(1429,p 0x1294913463142908)] ?_
  decide +kernel

theorem step24653 : Forces 14 118 11 [1,6,8,0,4,0,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45663⟩, True.intro⟩, step45664⟩, step45665⟩, True.intro⟩, step45666⟩, True.intro⟩, step45667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45668 : Forces 14 118 12 [1,6,8,0,4,0,0,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step45669 : Forces 14 118 12 [1,6,8,11,4,0,0,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step45670 : Forces 14 118 12 [1,6,8,0,4,11,0,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step84227 : Forces 14 118 13 [1,6,8,0,4,0,11,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84228 : Forces 14 118 13 [1,6,8,12,4,0,11,0,10,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step131613 : Forces 14 118 14 [1,6,8,0,4,12,11,0,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131614 : Forces 14 118 14 [1,6,8,13,4,12,11,0,10,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step131615 : Forces 14 118 14 [1,6,8,0,4,12,11,13,10,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step131616 : Forces 14 118 14 [1,6,8,0,4,12,11,0,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84229 : Forces 14 118 13 [1,6,8,0,4,12,11,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step131613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131615⟩, True.intro⟩, True.intro⟩, step131616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84230 : Forces 14 118 13 [1,6,8,0,4,0,11,12,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step84231 : Forces 14 118 13 [1,6,8,0,4,0,11,0,10,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45671 : Forces 14 118 12 [1,6,8,0,4,0,11,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step84227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84228⟩, True.intro⟩, step84229⟩, True.intro⟩, step84230⟩, True.intro⟩, True.intro⟩, step84231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84232 : Forces 14 118 13 [1,6,8,0,4,0,0,11,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84233 : Forces 14 118 13 [1,6,8,12,4,0,0,11,10,9,0,2,3] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step131617 : Forces 14 118 14 [1,6,8,0,4,12,0,11,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131618 : Forces 14 118 14 [1,6,8,13,4,12,0,11,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step184829 : Forces 14 118 18 [1,6,8,0,4,12,13,11,10,9,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184830 : Forces 14 118 18 [1,6,8,17,4,12,13,11,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step184831 : Forces 14 118 18 [1,6,8,0,4,12,13,11,10,9,17,2,3] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step180543 : Forces 14 118 17 [1,6,8,0,4,12,13,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step184829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173419 : Forces 14 118 16 [1,6,8,0,4,12,13,11,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180543
  decide +kernel

theorem step160063 : Forces 14 118 15 [1,6,8,0,4,12,13,11,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173419
  decide +kernel

theorem step131619 : Forces 14 118 14 [1,6,8,0,4,12,13,11,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160063
  decide +kernel

theorem step131620 : Forces 14 118 14 [1,6,8,0,4,12,0,11,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step84234 : Forces 14 118 13 [1,6,8,0,4,12,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step131617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131618⟩, True.intro⟩, True.intro⟩, step131619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84235 : Forces 14 118 13 [1,6,8,0,4,0,12,11,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step84236 : Forces 14 118 13 [1,6,8,0,4,0,0,11,10,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45672 : Forces 14 118 12 [1,6,8,0,4,0,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step84232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84233⟩, True.intro⟩, step84234⟩, step84235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45673 : Forces 14 118 12 [1,6,8,0,4,0,0,0,10,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d54c831478c41852082902),(2,p 0x55344731468841842082102),(2,p 0x4d13c63142108)] ?_
  decide +kernel

theorem step24654 : Forces 14 118 11 [1,6,8,0,4,0,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step45668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45669⟩, True.intro⟩, step45670⟩, step45671⟩, step45672⟩, True.intro⟩, True.intro⟩, step45673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24655 : Forces 14 118 11 [1,6,8,0,4,0,0,0,0,9,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13133 : Forces 14 118 10 [1,6,8,0,4,0,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step24649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24650⟩, True.intro⟩, step24651⟩, step24652⟩, step24653⟩, step24654⟩, True.intro⟩, step24655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13134 : Forces 14 118 10 [1,6,8,0,4,0,0,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step6228 : Forces 14 118 9 [1,6,0,8,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(690,p 0x1b6db5d54c8314398834518828c2),(344,p 0x1b6d755344831439882c518828c2),(345,p 0x316b2689e318c)] ?_
  decide +kernel

theorem step13135 : Forces 14 118 10 [1,6,0,0,4,8,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step13136 : Forces 14 118 10 [1,6,9,0,4,8,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0xdb6daa992730839478c41862083102),(3077,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step13137 : Forces 14 118 10 [1,6,0,9,4,8,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(189,p 0xdb6daea92730839441c83c618830c2),(566,p 0xdb6daea92730839439c834518828c2),(188,p 0xdb6daa992730839439c834518828c2),(378,p 0x316b2239ce)] ?_
  decide +kernel

theorem step13138 : Forces 14 118 10 [1,6,0,0,4,8,9,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(204,p 0xdb6db2520e29061282913c618830c2),(408,p 0xdb6daa520e250612828f34518828c2),(204,p 0xdb6aa6420e210610828d24318818c2),(408,p 0x36baa990838b1c318818c2),(409,p 0x36aaa890838b1c318818c2)] ?_
  decide +kernel

theorem step24656 : Forces 14 118 11 [1,6,0,0,4,8,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step45674 : Forces 14 118 12 [1,6,10,0,4,8,0,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45675 : Forces 14 118 12 [1,6,10,11,4,8,0,9,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step45676 : Forces 14 118 12 [1,6,10,0,4,8,11,9,0,0,0,2,3] [] Required := by
  refine priced 10003 [(435,p 0x36db66250292714930949488e41862083102),(1739,p 0x6d54c94a02908),(2609,p 0x5294)] ?_
  decide +kernel

theorem step45677 : Forces 14 118 12 [1,6,10,0,4,8,0,9,11,0,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48c520a92730939478c41862083102),(357,p 0x1b54a52488e73073942908),(536,p 0x64a52839ce),(179,p 0xa52839ce)] ?_
  decide +kernel

theorem step131621 : Forces 14 118 14 [1,6,10,0,4,8,0,9,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step131622 : Forces 14 118 14 [1,6,10,13,4,8,0,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step160064 : Forces 14 118 15 [1,6,10,0,4,8,13,9,0,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160065 : Forces 14 118 15 [1,6,10,14,4,8,13,9,0,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step160066 : Forces 14 118 15 [1,6,10,0,4,8,13,9,14,11,0,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step160067 : Forces 14 118 15 [1,6,10,0,4,8,13,9,0,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131623 : Forces 14 118 14 [1,6,10,0,4,8,13,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step160064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160066⟩, True.intro⟩, step160067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160068 : Forces 14 118 15 [1,6,10,0,4,8,0,9,13,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160069 : Forces 14 118 15 [1,6,10,14,4,8,0,9,13,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step160070 : Forces 14 118 15 [1,6,10,0,4,8,14,9,13,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step160071 : Forces 14 118 15 [1,6,10,0,4,8,0,9,13,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131624 : Forces 14 118 14 [1,6,10,0,4,8,0,9,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step160068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160069⟩, True.intro⟩, True.intro⟩, step160070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131625 : Forces 14 118 14 [1,6,10,0,4,8,0,9,0,11,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step84237 : Forces 14 118 13 [1,6,10,0,4,8,0,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step131621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131622⟩, True.intro⟩, True.intro⟩, step131623⟩, True.intro⟩, step131624⟩, True.intro⟩, step131625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45678 : Forces 14 118 12 [1,6,10,0,4,8,0,9,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84237
  decide +kernel

theorem step45679 : Forces 14 118 12 [1,6,10,0,4,8,0,9,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24657 : Forces 14 118 11 [1,6,10,0,4,8,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45675⟩, True.intro⟩, True.intro⟩, step45676⟩, True.intro⟩, step45677⟩, step45678⟩, step45679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24658 : Forces 14 118 11 [1,6,0,10,4,8,0,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db6cb4a0a92730839441c834518828c2),(334,p 0x6db6cb4a0a92730839439c834518828c2),(333,p 0x6db64a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step24659 : Forces 14 118 11 [1,6,0,0,4,8,10,9,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step24660 : Forces 14 118 11 [1,6,0,0,4,8,0,9,10,0,0,2,3] [] Required := by
  refine priced 5001 [(29,p 0x6db35491aa41528e614729134618830c2),(322,p 0x6db35491aa41524e612728f34618830c2),(117,p 0x36a94a4911ce60e728b1c318818c2),(29,p 0xd94a5111ce60e728b1c318818c2),(117,p 0xd94a5111ce60e72891c318818c2)] ?_
  decide +kernel

theorem step45680 : Forces 14 118 12 [1,6,0,0,4,8,0,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step131626 : Forces 14 118 14 [1,6,11,0,4,8,0,9,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step131627 : Forces 14 118 14 [1,6,11,13,4,8,0,9,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step160072 : Forces 14 118 15 [1,6,11,0,4,8,13,9,0,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160073 : Forces 14 118 15 [1,6,11,14,4,8,13,9,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step173420 : Forces 14 118 16 [1,6,11,0,4,8,13,9,14,10,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173421 : Forces 14 118 16 [1,6,11,15,4,8,13,9,14,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step173422 : Forces 14 118 16 [1,6,11,0,4,8,13,9,14,10,15,2,3] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step160074 : Forces 14 118 15 [1,6,11,0,4,8,13,9,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step173420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160075 : Forces 14 118 15 [1,6,11,0,4,8,13,9,0,10,14,2,3] [] Required := by
  refine priced 10001 [(667,p 0x5494a068a41842082102),(2666,p 0x5494a02908)] ?_
  decide +kernel

theorem step131628 : Forces 14 118 14 [1,6,11,0,4,8,13,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step160072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160074⟩, True.intro⟩, step160075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160076 : Forces 14 118 15 [1,6,11,0,4,8,0,9,13,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160077 : Forces 14 118 15 [1,6,11,14,4,8,0,9,13,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step160078 : Forces 14 118 15 [1,6,11,0,4,8,14,9,13,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step160079 : Forces 14 118 15 [1,6,11,0,4,8,0,9,13,10,14,2,3] [] Required := by
  refine priced 10003 [(667,p 0xa92730939478c41862083102),(666,p 0x88e73073942908)] ?_
  decide +kernel

theorem step131629 : Forces 14 118 14 [1,6,11,0,4,8,0,9,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step160076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160077⟩, True.intro⟩, True.intro⟩, step160078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131630 : Forces 14 118 14 [1,6,11,0,4,8,0,9,0,10,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84238 : Forces 14 118 13 [1,6,11,0,4,8,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131627⟩, True.intro⟩, True.intro⟩, step131628⟩, True.intro⟩, step131629⟩, True.intro⟩, step131630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45681 : Forces 14 118 12 [1,6,11,0,4,8,0,9,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84238
  decide +kernel

theorem step45682 : Forces 14 118 12 [1,6,0,11,4,8,0,9,0,10,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step131631 : Forces 14 118 14 [1,6,0,0,4,8,11,9,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131632 : Forces 14 118 14 [1,6,13,0,4,8,11,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131633 : Forces 14 118 14 [1,6,0,13,4,8,11,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(385,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step131634 : Forces 14 118 14 [1,6,0,0,4,8,11,9,13,10,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step131635 : Forces 14 118 14 [1,6,0,0,4,8,11,9,0,10,13,2,3] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step84239 : Forces 14 118 13 [1,6,0,0,4,8,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131632⟩, step131633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131634⟩, True.intro⟩, step131635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45683 : Forces 14 118 12 [1,6,0,0,4,8,11,9,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84239
  decide +kernel

theorem step45684 : Forces 14 118 12 [1,6,0,0,4,8,0,9,11,10,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step45685 : Forces 14 118 12 [1,6,0,0,4,8,0,9,0,10,11,2,3] [] Required := by
  refine priced 20 [(1,p 0xd9a941524e612728f34618830c2),(1,p 0xa92941120e60e728d2c318818c2),(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24661 : Forces 14 118 11 [1,6,0,0,4,8,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45681⟩, step45682⟩, True.intro⟩, True.intro⟩, step45683⟩, True.intro⟩, step45684⟩, True.intro⟩, step45685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24662 : Forces 14 118 11 [1,6,0,0,4,8,0,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step13139 : Forces 14 118 10 [1,6,0,0,4,8,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24657⟩, step24658⟩, True.intro⟩, True.intro⟩, step24659⟩, True.intro⟩, step24660⟩, step24661⟩, step24662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13140 : Forces 14 118 10 [1,6,0,0,4,8,0,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0xdb66a9265524e612728f34618830c2),(333,p 0xdb252924d11ce60e728b1c318818c2),(333,p 0xdaa52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step24663 : Forces 14 118 11 [1,6,0,0,4,8,0,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step45686 : Forces 14 118 12 [1,6,10,0,4,8,0,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step45687 : Forces 14 118 12 [1,6,10,11,4,8,0,0,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step45688 : Forces 14 118 12 [1,6,10,0,4,8,11,0,0,9,0,2,3] [] Required := by
  refine priced 9997 [(638,p 0x366ad46d5290712830841478c41862083102),(851,p 0xd98b5154c841c2908),(1064,p 0x264210),(638,p 0x4210)] ?_
  decide +kernel

theorem step131636 : Forces 14 118 14 [1,6,10,0,4,8,0,11,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step131637 : Forces 14 118 14 [1,6,10,13,4,8,0,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step160080 : Forces 14 118 15 [1,6,10,0,4,8,13,11,0,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160081 : Forces 14 118 15 [1,6,10,14,4,8,13,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step160082 : Forces 14 118 15 [1,6,10,0,4,8,13,11,14,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step160083 : Forces 14 118 15 [1,6,10,0,4,8,13,11,0,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131638 : Forces 14 118 14 [1,6,10,0,4,8,13,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step160080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160082⟩, True.intro⟩, step160083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160084 : Forces 14 118 15 [1,6,10,0,4,8,0,11,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160085 : Forces 14 118 15 [1,6,10,14,4,8,0,11,13,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step160086 : Forces 14 118 15 [1,6,10,0,4,8,14,11,13,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step160087 : Forces 14 118 15 [1,6,10,0,4,8,0,11,13,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131639 : Forces 14 118 14 [1,6,10,0,4,8,0,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160085⟩, True.intro⟩, True.intro⟩, step160086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131640 : Forces 14 118 14 [1,6,10,0,4,8,0,11,0,9,13,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6ca4a0990730839468c41852082902),(834,p 0x5494a088e73073942908),(833,p 0x94a439ce)] ?_
  decide +kernel

theorem step84240 : Forces 14 118 13 [1,6,10,0,4,8,0,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131637⟩, True.intro⟩, True.intro⟩, step131638⟩, True.intro⟩, step131639⟩, True.intro⟩, step131640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45689 : Forces 14 118 12 [1,6,10,0,4,8,0,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84240
  decide +kernel

theorem step45690 : Forces 14 118 12 [1,6,10,0,4,8,0,0,11,9,0,2,3] [] Required := by
  refine priced 10004 [(698,p 0x366ad4356932a92730939478c41862083102),(465,p 0x1b316a2688e73073942908),(232,p 0x2239ce),(233,p 0x39ce)] ?_
  decide +kernel

theorem step45691 : Forces 14 118 12 [1,6,10,0,4,8,0,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24664 : Forces 14 118 11 [1,6,10,0,4,8,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45687⟩, True.intro⟩, True.intro⟩, step45688⟩, step45689⟩, step45690⟩, True.intro⟩, step45691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24665 : Forces 14 118 11 [1,6,0,10,4,8,0,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step45692 : Forces 14 118 12 [1,6,0,0,4,8,10,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step45693 : Forces 14 118 12 [1,6,11,0,4,8,10,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step45694 : Forces 14 118 12 [1,6,0,11,4,8,10,0,0,9,0,2,3] [] Required := by
  refine priced 9998 [(61,p 0x1b356a36d9483894184a0a34518828c2),(484,p 0x1b356a36b9483894184a0a34518828c2),(364,p 0x1b356a2ea928388418420a2c518828c2),(303,p 0x6cc5a8aa6420e1c318818c2),(121,p 0xd5ac9a6420e1c318818c2),(61,p 0x4210)] ?_
  decide +kernel

theorem step131641 : Forces 14 118 14 [1,6,0,0,4,8,10,11,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step160088 : Forces 14 118 15 [1,6,13,0,4,8,10,11,0,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160089 : Forces 14 118 15 [1,6,13,14,4,8,10,11,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step160090 : Forces 14 118 15 [1,6,13,0,4,8,10,11,14,9,0,2,3] [] Required := by
  refine priced 10002 [(606,p 0x1b356a1ab48d5a088e41862083102),(455,p 0x6cd5a82908)] ?_
  decide +kernel

theorem step160091 : Forces 14 118 15 [1,6,13,0,4,8,10,11,0,9,14,2,3] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step131642 : Forces 14 118 14 [1,6,13,0,4,8,10,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step160088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160090⟩, True.intro⟩, step160091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131643 : Forces 14 118 14 [1,6,0,13,4,8,10,11,0,9,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(385,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step131644 : Forces 14 118 14 [1,6,0,0,4,8,10,11,13,9,0,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step131645 : Forces 14 118 14 [1,6,0,0,4,8,10,11,0,9,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step84241 : Forces 14 118 13 [1,6,0,0,4,8,10,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131642⟩, step131643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131644⟩, True.intro⟩, step131645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45695 : Forces 14 118 12 [1,6,0,0,4,8,10,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84241
  decide +kernel

theorem step45696 : Forces 14 118 12 [1,6,0,0,4,8,10,0,11,9,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x366ad435692a520e250612828f34518828c2),(540,p 0x6cc5a8990838b1c318818c2),(271,p 0x842018c6)] ?_
  decide +kernel

theorem step45697 : Forces 14 118 12 [1,6,0,0,4,8,10,0,0,9,11,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step24666 : Forces 14 118 11 [1,6,0,0,4,8,10,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45693⟩, step45694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45695⟩, step45696⟩, True.intro⟩, step45697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45698 : Forces 14 118 12 [1,6,0,0,4,8,0,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step131646 : Forces 14 118 14 [1,6,11,0,4,8,0,10,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step131647 : Forces 14 118 14 [1,6,11,13,4,8,0,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step160092 : Forces 14 118 15 [1,6,11,0,4,8,13,10,0,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160093 : Forces 14 118 15 [1,6,11,14,4,8,13,10,0,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step160094 : Forces 14 118 15 [1,6,11,0,4,8,13,10,14,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step160095 : Forces 14 118 15 [1,6,11,0,4,8,13,10,0,9,14,2,3] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step131648 : Forces 14 118 14 [1,6,11,0,4,8,13,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step160092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160094⟩, True.intro⟩, step160095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160096 : Forces 14 118 15 [1,6,11,0,4,8,0,10,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160097 : Forces 14 118 15 [1,6,11,14,4,8,0,10,13,9,0,2,3] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step160098 : Forces 14 118 15 [1,6,11,0,4,8,14,10,13,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step160099 : Forces 14 118 15 [1,6,11,0,4,8,0,10,13,9,14,2,3] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step131649 : Forces 14 118 14 [1,6,11,0,4,8,0,10,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160097⟩, True.intro⟩, True.intro⟩, step160098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131650 : Forces 14 118 14 [1,6,11,0,4,8,0,10,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84242 : Forces 14 118 13 [1,6,11,0,4,8,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131647⟩, True.intro⟩, True.intro⟩, step131648⟩, True.intro⟩, step131649⟩, True.intro⟩, step131650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45699 : Forces 14 118 12 [1,6,11,0,4,8,0,10,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84242
  decide +kernel

theorem step45700 : Forces 14 118 12 [1,6,0,11,4,8,0,10,0,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step131651 : Forces 14 118 14 [1,6,0,0,4,8,11,10,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131652 : Forces 14 118 14 [1,6,13,0,4,8,11,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step131653 : Forces 14 118 14 [1,6,0,13,4,8,11,10,0,9,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(385,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step131654 : Forces 14 118 14 [1,6,0,0,4,8,11,10,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step131655 : Forces 14 118 14 [1,6,0,0,4,8,11,10,0,9,13,2,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step84243 : Forces 14 118 13 [1,6,0,0,4,8,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131652⟩, step131653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131654⟩, True.intro⟩, step131655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45701 : Forces 14 118 12 [1,6,0,0,4,8,11,10,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step84243
  decide +kernel

theorem step45702 : Forces 14 118 12 [1,6,0,0,4,8,0,10,11,9,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step45703 : Forces 14 118 12 [1,6,0,0,4,8,0,10,0,9,11,2,3] [] Required := by
  refine priced 20 [(1,p 0xd9a941524e612728f34618830c2),(1,p 0xa92941120e60e728d2c318818c2),(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24667 : Forces 14 118 11 [1,6,0,0,4,8,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45699⟩, step45700⟩, True.intro⟩, True.intro⟩, step45701⟩, True.intro⟩, step45702⟩, True.intro⟩, step45703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24668 : Forces 14 118 11 [1,6,0,0,4,8,0,0,10,9,0,2,3] [] Required := by
  refine priced 101 [(3,p 0x6cd5a86ad26d528e612728f34618830c2),(4,p 0x6cd5a86ad25d524e612728f34618830c2),(5,p 0x3662d44d11ce60e728b1c318818c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step24669 : Forces 14 118 11 [1,6,0,0,4,8,0,0,0,9,10,2,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step13141 : Forces 14 118 10 [1,6,0,0,4,8,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step24663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24664⟩, step24665⟩, True.intro⟩, True.intro⟩, step24666⟩, step24667⟩, step24668⟩, True.intro⟩, step24669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13142 : Forces 14 118 10 [1,6,0,0,4,8,0,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(488,p 0x6db55320e610728f34518828c2),(488,p 0x6d54d120e60e728d1c318818c2),(244,p 0x2a9a688e73091c318818c2),(975,p 0xaa698e73891c318818c2),(1951,p 0x55344739c2108)] ?_
  decide +kernel

theorem step6229 : Forces 14 118 9 [1,6,0,0,4,8,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13136⟩, step13137⟩, True.intro⟩, True.intro⟩, step13138⟩, step13139⟩, step13140⟩, step13141⟩, step13142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13143 : Forces 14 118 10 [1,6,0,0,4,0,8,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
