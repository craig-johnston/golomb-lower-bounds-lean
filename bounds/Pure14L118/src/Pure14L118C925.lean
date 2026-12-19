import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40392 : Forces 14 118 11 [1,6,0,0,9,0,8,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step77567 : Forces 14 118 12 [1,6,10,0,9,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77568 : Forces 14 118 12 [1,6,10,11,9,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step125634 : Forces 14 118 13 [1,6,10,0,9,11,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125635 : Forces 14 118 13 [1,6,10,12,9,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step125636 : Forces 14 118 13 [1,6,10,0,9,11,8,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step125637 : Forces 14 118 13 [1,6,10,0,9,11,8,0,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125638 : Forces 14 118 13 [1,6,10,0,9,11,8,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77569 : Forces 14 118 12 [1,6,10,0,9,11,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125636⟩, True.intro⟩, step125637⟩, step125638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125639 : Forces 14 118 13 [1,6,10,0,9,0,8,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125640 : Forces 14 118 13 [1,6,10,12,9,0,8,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa48a520528e4c83143988),(834,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step157113 : Forces 14 118 14 [1,6,10,0,9,12,8,11,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step157114 : Forces 14 118 14 [1,6,10,13,9,12,8,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step157115 : Forces 14 118 14 [1,6,10,0,9,12,8,11,4,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157116 : Forces 14 118 14 [1,6,10,0,9,12,8,11,4,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step125641 : Forces 14 118 13 [1,6,10,0,9,12,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157115⟩, step157116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125642 : Forces 14 118 13 [1,6,10,0,9,0,8,11,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125643 : Forces 14 118 13 [1,6,10,0,9,0,8,11,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77570 : Forces 14 118 12 [1,6,10,0,9,0,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125640⟩, True.intro⟩, step125641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125642⟩, step125643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125644 : Forces 14 118 13 [1,6,10,0,9,0,8,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step125645 : Forces 14 118 13 [1,6,10,12,9,0,8,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c99062873103186)] ?_
  decide +kernel

theorem step157117 : Forces 14 118 14 [1,6,10,0,9,12,8,0,4,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157118 : Forces 14 118 14 [1,6,10,13,9,12,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step157119 : Forces 14 118 14 [1,6,10,0,9,12,8,13,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step157120 : Forces 14 118 14 [1,6,10,0,9,12,8,0,4,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step125646 : Forces 14 118 13 [1,6,10,0,9,12,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step157117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157119⟩, True.intro⟩, True.intro⟩, step157120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125647 : Forces 14 118 13 [1,6,10,0,9,0,8,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step125648 : Forces 14 118 13 [1,6,10,0,9,0,8,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77571 : Forces 14 118 12 [1,6,10,0,9,0,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125645⟩, True.intro⟩, step125646⟩, True.intro⟩, step125647⟩, True.intro⟩, True.intro⟩, step125648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77572 : Forces 14 118 12 [1,6,10,0,9,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40393 : Forces 14 118 11 [1,6,10,0,9,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77568⟩, True.intro⟩, step77569⟩, True.intro⟩, step77570⟩, True.intro⟩, step77571⟩, step77572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77573 : Forces 14 118 12 [1,6,0,10,9,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77574 : Forces 14 118 12 [1,6,11,10,9,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step77575 : Forces 14 118 12 [1,6,0,10,9,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step77576 : Forces 14 118 12 [1,6,0,10,9,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step77577 : Forces 14 118 12 [1,6,0,10,9,0,8,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step125649 : Forces 14 118 13 [1,6,0,10,9,0,8,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125650 : Forces 14 118 13 [1,6,12,10,9,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step157121 : Forces 14 118 14 [1,6,0,10,9,12,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157122 : Forces 14 118 14 [1,6,13,10,9,12,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157123 : Forces 14 118 14 [1,6,0,10,9,12,8,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157124 : Forces 14 118 14 [1,6,0,10,9,12,8,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step125651 : Forces 14 118 13 [1,6,0,10,9,12,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157123⟩, True.intro⟩, step157124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125652 : Forces 14 118 13 [1,6,0,10,9,0,8,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125653 : Forces 14 118 13 [1,6,0,10,9,0,8,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77578 : Forces 14 118 12 [1,6,0,10,9,0,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125650⟩, True.intro⟩, True.intro⟩, step125651⟩, True.intro⟩, step125652⟩, True.intro⟩, step125653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40394 : Forces 14 118 11 [1,6,0,10,9,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77574⟩, True.intro⟩, True.intro⟩, step77575⟩, True.intro⟩, step77576⟩, True.intro⟩, step77577⟩, step77578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77579 : Forces 14 118 12 [1,6,0,0,9,10,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77580 : Forces 14 118 12 [1,6,11,0,9,10,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step125654 : Forces 14 118 13 [1,6,0,11,9,10,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125655 : Forces 14 118 13 [1,6,12,11,9,10,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125656 : Forces 14 118 13 [1,6,0,11,9,10,8,12,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125657 : Forces 14 118 13 [1,6,0,11,9,10,8,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step157125 : Forces 14 118 14 [1,6,0,11,9,10,8,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157126 : Forces 14 118 14 [1,6,13,11,9,10,8,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step157127 : Forces 14 118 14 [1,6,0,11,9,10,8,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step157128 : Forces 14 118 14 [1,6,0,11,9,10,8,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125658 : Forces 14 118 13 [1,6,0,11,9,10,8,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157127⟩, True.intro⟩, step157128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77581 : Forces 14 118 12 [1,6,0,11,9,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125656⟩, True.intro⟩, step125657⟩, step125658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77582 : Forces 14 118 12 [1,6,0,0,9,10,8,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step125659 : Forces 14 118 13 [1,6,0,0,9,10,8,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125660 : Forces 14 118 13 [1,6,12,0,9,10,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125661 : Forces 14 118 13 [1,6,0,12,9,10,8,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125662 : Forces 14 118 13 [1,6,0,0,9,10,8,12,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125663 : Forces 14 118 13 [1,6,0,0,9,10,8,0,4,11,12,3,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step77583 : Forces 14 118 12 [1,6,0,0,9,10,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125660⟩, step125661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125662⟩, True.intro⟩, True.intro⟩, step125663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125664 : Forces 14 118 13 [1,6,0,0,9,10,8,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125665 : Forces 14 118 13 [1,6,12,0,9,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157129 : Forces 14 118 14 [1,6,0,12,9,10,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157130 : Forces 14 118 14 [1,6,13,12,9,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step157131 : Forces 14 118 14 [1,6,0,12,9,10,8,13,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157132 : Forces 14 118 14 [1,6,0,12,9,10,8,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step125666 : Forces 14 118 13 [1,6,0,12,9,10,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157131⟩, True.intro⟩, step157132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125667 : Forces 14 118 13 [1,6,0,0,9,10,8,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125668 : Forces 14 118 13 [1,6,0,0,9,10,8,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77584 : Forces 14 118 12 [1,6,0,0,9,10,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125665⟩, step125666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125667⟩, True.intro⟩, step125668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40395 : Forces 14 118 11 [1,6,0,0,9,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77580⟩, step77581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77582⟩, True.intro⟩, step77583⟩, step77584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77585 : Forces 14 118 12 [1,6,0,0,9,0,8,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step77586 : Forces 14 118 12 [1,6,11,0,9,0,8,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step125669 : Forces 14 118 13 [1,6,0,11,9,0,8,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125670 : Forces 14 118 13 [1,6,12,11,9,0,8,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step125671 : Forces 14 118 13 [1,6,0,11,9,12,8,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125672 : Forces 14 118 13 [1,6,0,11,9,0,8,10,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step157133 : Forces 14 118 14 [1,6,0,11,9,0,8,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step157134 : Forces 14 118 14 [1,6,13,11,9,0,8,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step157135 : Forces 14 118 14 [1,6,0,11,9,13,8,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step157136 : Forces 14 118 14 [1,6,0,11,9,0,8,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125673 : Forces 14 118 13 [1,6,0,11,9,0,8,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157134⟩, True.intro⟩, True.intro⟩, step157135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77587 : Forces 14 118 12 [1,6,0,11,9,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125670⟩, True.intro⟩, True.intro⟩, step125671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125672⟩, step125673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77588 : Forces 14 118 12 [1,6,0,0,9,11,8,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step77589 : Forces 14 118 12 [1,6,0,0,9,0,8,10,4,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step77590 : Forces 14 118 12 [1,6,0,0,9,0,8,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40396 : Forces 14 118 11 [1,6,0,0,9,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77586⟩, step77587⟩, True.intro⟩, step77588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77589⟩, step77590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40397 : Forces 14 118 11 [1,6,0,0,9,0,8,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x6cd5a86ad264a41ca92628f34518828c2),(482,p 0x6cd5a86ad254a41c990628f2c518828c2),(241,p 0x6cd5a86ad254a41c990628d2c518828c2),(241,p 0x6cd5a86ad254a41c98e628d2c418820c2),(603,p 0x631818c6)] ?_
  decide +kernel

theorem step77591 : Forces 14 118 12 [1,6,0,0,9,0,8,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step125674 : Forces 14 118 13 [1,6,11,0,9,0,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step125675 : Forces 14 118 13 [1,6,11,12,9,0,8,0,4,0,10,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35492a4a0e4473143188),(2000,p 0xa94a49321071e318a)] ?_
  decide +kernel

theorem step172051 : Forces 14 118 15 [1,6,11,0,9,12,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184459 : Forces 14 118 17 [1,6,11,14,9,12,8,0,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184460 : Forces 14 118 17 [1,6,11,14,9,12,8,16,4,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step184461 : Forces 14 118 17 [1,6,11,14,9,12,8,0,4,16,10,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step180034 : Forces 14 118 16 [1,6,11,14,9,12,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184460⟩, True.intro⟩, step184461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172052 : Forces 14 118 15 [1,6,11,14,9,12,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180034
  decide +kernel

theorem step172053 : Forces 14 118 15 [1,6,11,0,9,12,8,14,4,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step172054 : Forces 14 118 15 [1,6,11,0,9,12,8,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157137 : Forces 14 118 14 [1,6,11,0,9,12,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172053⟩, True.intro⟩, step172054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125676 : Forces 14 118 13 [1,6,11,0,9,12,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157137
  decide +kernel

theorem step125677 : Forces 14 118 13 [1,6,11,0,9,0,8,12,4,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step125678 : Forces 14 118 13 [1,6,11,0,9,0,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step77592 : Forces 14 118 12 [1,6,11,0,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125675⟩, True.intro⟩, step125676⟩, True.intro⟩, step125677⟩, True.intro⟩, step125678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125679 : Forces 14 118 13 [1,6,0,11,9,0,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172055 : Forces 14 118 15 [1,6,12,11,9,0,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step172056 : Forces 14 118 15 [1,6,12,11,9,14,8,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step172057 : Forces 14 118 15 [1,6,12,11,9,0,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step172058 : Forces 14 118 15 [1,6,12,11,9,0,8,0,4,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step157138 : Forces 14 118 14 [1,6,12,11,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172056⟩, True.intro⟩, step172057⟩, True.intro⟩, step172058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125680 : Forces 14 118 13 [1,6,12,11,9,0,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157138
  decide +kernel

theorem step125681 : Forces 14 118 13 [1,6,0,11,9,12,8,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125682 : Forces 14 118 13 [1,6,0,11,9,0,8,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125683 : Forces 14 118 13 [1,6,0,11,9,0,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77593 : Forces 14 118 12 [1,6,0,11,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125680⟩, True.intro⟩, True.intro⟩, step125681⟩, True.intro⟩, step125682⟩, True.intro⟩, step125683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125684 : Forces 14 118 13 [1,6,0,0,9,11,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125685 : Forces 14 118 13 [1,6,12,0,9,11,8,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step172059 : Forces 14 118 15 [1,6,0,12,9,11,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172060 : Forces 14 118 15 [1,6,14,12,9,11,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step184462 : Forces 14 118 17 [1,6,0,12,9,11,8,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184463 : Forces 14 118 17 [1,6,16,12,9,11,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step184464 : Forces 14 118 17 [1,6,0,12,9,11,8,14,4,16,10,3,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step180035 : Forces 14 118 16 [1,6,0,12,9,11,8,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172061 : Forces 14 118 15 [1,6,0,12,9,11,8,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180035
  decide +kernel

theorem step172062 : Forces 14 118 15 [1,6,0,12,9,11,8,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step157139 : Forces 14 118 14 [1,6,0,12,9,11,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172061⟩, True.intro⟩, step172062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125686 : Forces 14 118 13 [1,6,0,12,9,11,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157139
  decide +kernel

theorem step125687 : Forces 14 118 13 [1,6,0,0,9,11,8,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125688 : Forces 14 118 13 [1,6,0,0,9,11,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step77594 : Forces 14 118 12 [1,6,0,0,9,11,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125685⟩, step125686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125687⟩, True.intro⟩, step125688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77595 : Forces 14 118 12 [1,6,0,0,9,0,8,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77596 : Forces 14 118 12 [1,6,0,0,9,0,8,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40398 : Forces 14 118 11 [1,6,0,0,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77592⟩, step77593⟩, True.intro⟩, step77594⟩, True.intro⟩, step77595⟩, True.intro⟩, step77596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21638 : Forces 14 118 10 [1,6,0,0,9,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40393⟩, step40394⟩, True.intro⟩, step40395⟩, True.intro⟩, step40396⟩, True.intro⟩, step40397⟩, step40398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40399 : Forces 14 118 11 [1,6,0,0,0,9,8,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step40400 : Forces 14 118 11 [1,6,10,0,0,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step77597 : Forces 14 118 12 [1,6,0,10,0,9,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77598 : Forces 14 118 12 [1,6,11,10,0,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125689 : Forces 14 118 13 [1,6,0,10,11,9,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125690 : Forces 14 118 13 [1,6,12,10,11,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step125691 : Forces 14 118 13 [1,6,0,10,11,9,8,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125692 : Forces 14 118 13 [1,6,0,10,11,9,8,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125693 : Forces 14 118 13 [1,6,0,10,11,9,8,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77599 : Forces 14 118 12 [1,6,0,10,11,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125691⟩, True.intro⟩, step125692⟩, step125693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125694 : Forces 14 118 13 [1,6,0,10,0,9,8,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125695 : Forces 14 118 13 [1,6,12,10,0,9,8,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157140 : Forces 14 118 14 [1,6,0,10,12,9,8,11,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step157141 : Forces 14 118 14 [1,6,13,10,12,9,8,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step157142 : Forces 14 118 14 [1,6,0,10,12,9,8,11,4,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step172063 : Forces 14 118 15 [1,6,0,10,12,9,8,11,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172064 : Forces 14 118 15 [1,6,14,10,12,9,8,11,4,0,13,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step172065 : Forces 14 118 15 [1,6,0,10,12,9,8,11,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157143 : Forces 14 118 14 [1,6,0,10,12,9,8,11,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125696 : Forces 14 118 13 [1,6,0,10,12,9,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157142⟩, step157143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125697 : Forces 14 118 13 [1,6,0,10,0,9,8,11,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125698 : Forces 14 118 13 [1,6,0,10,0,9,8,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77600 : Forces 14 118 12 [1,6,0,10,0,9,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125695⟩, True.intro⟩, step125696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125697⟩, step125698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77601 : Forces 14 118 12 [1,6,0,10,0,9,8,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125699 : Forces 14 118 13 [1,6,0,10,0,9,8,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step157144 : Forces 14 118 14 [1,6,12,10,0,9,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157145 : Forces 14 118 14 [1,6,12,10,13,9,8,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step157146 : Forces 14 118 14 [1,6,12,10,0,9,8,13,4,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157147 : Forces 14 118 14 [1,6,12,10,0,9,8,0,4,13,11,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step125700 : Forces 14 118 13 [1,6,12,10,0,9,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157145⟩, True.intro⟩, True.intro⟩, step157146⟩, True.intro⟩, step157147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157148 : Forces 14 118 14 [1,6,0,10,12,9,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157149 : Forces 14 118 14 [1,6,13,10,12,9,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step157150 : Forces 14 118 14 [1,6,0,10,12,9,8,13,4,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157151 : Forces 14 118 14 [1,6,0,10,12,9,8,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step125701 : Forces 14 118 13 [1,6,0,10,12,9,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157150⟩, True.intro⟩, step157151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125702 : Forces 14 118 13 [1,6,0,10,0,9,8,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125703 : Forces 14 118 13 [1,6,0,10,0,9,8,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77602 : Forces 14 118 12 [1,6,0,10,0,9,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125700⟩, True.intro⟩, step125701⟩, True.intro⟩, True.intro⟩, step125702⟩, True.intro⟩, step125703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40401 : Forces 14 118 11 [1,6,0,10,0,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77598⟩, True.intro⟩, step77599⟩, True.intro⟩, True.intro⟩, step77600⟩, True.intro⟩, step77601⟩, step77602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77603 : Forces 14 118 12 [1,6,0,0,10,9,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77604 : Forces 14 118 12 [1,6,11,0,10,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125704 : Forces 14 118 13 [1,6,0,11,10,9,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125705 : Forces 14 118 13 [1,6,12,11,10,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step157152 : Forces 14 118 14 [1,6,0,11,10,9,8,12,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step157153 : Forces 14 118 14 [1,6,13,11,10,9,8,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step157154 : Forces 14 118 14 [1,6,0,11,10,9,8,12,4,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157155 : Forces 14 118 14 [1,6,0,11,10,9,8,12,4,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step125706 : Forces 14 118 13 [1,6,0,11,10,9,8,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157154⟩, step157155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125707 : Forces 14 118 13 [1,6,0,11,10,9,8,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125708 : Forces 14 118 13 [1,6,0,11,10,9,8,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77605 : Forces 14 118 12 [1,6,0,11,10,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125706⟩, True.intro⟩, step125707⟩, step125708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77606 : Forces 14 118 12 [1,6,0,0,10,9,8,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step125709 : Forces 14 118 13 [1,6,0,0,10,9,8,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125710 : Forces 14 118 13 [1,6,12,0,10,9,8,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step125711 : Forces 14 118 13 [1,6,0,12,10,9,8,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125712 : Forces 14 118 13 [1,6,0,0,10,9,8,12,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125713 : Forces 14 118 13 [1,6,0,0,10,9,8,0,4,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77607 : Forces 14 118 12 [1,6,0,0,10,9,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125710⟩, step125711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125712⟩, True.intro⟩, True.intro⟩, step125713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125714 : Forces 14 118 13 [1,6,0,0,10,9,8,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125715 : Forces 14 118 13 [1,6,12,0,10,9,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step157156 : Forces 14 118 14 [1,6,0,12,10,9,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157157 : Forces 14 118 14 [1,6,13,12,10,9,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step157158 : Forces 14 118 14 [1,6,0,12,10,9,8,13,4,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157159 : Forces 14 118 14 [1,6,0,12,10,9,8,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step125716 : Forces 14 118 13 [1,6,0,12,10,9,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157158⟩, True.intro⟩, step157159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125717 : Forces 14 118 13 [1,6,0,0,10,9,8,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125718 : Forces 14 118 13 [1,6,0,0,10,9,8,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77608 : Forces 14 118 12 [1,6,0,0,10,9,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125715⟩, step125716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125717⟩, True.intro⟩, step125718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40402 : Forces 14 118 11 [1,6,0,0,10,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77604⟩, step77605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77606⟩, True.intro⟩, step77607⟩, step77608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77609 : Forces 14 118 12 [1,6,0,0,0,9,8,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step77610 : Forces 14 118 12 [1,6,11,0,0,9,8,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step125719 : Forces 14 118 13 [1,6,0,11,0,9,8,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125720 : Forces 14 118 13 [1,6,12,11,0,9,8,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step125721 : Forces 14 118 13 [1,6,0,11,12,9,8,10,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35491aa40c51c528c3c618830c2),(1,p 0xdaa529224318818c2),(1,p 0xdaa52921c318818c2)] ?_
  decide +kernel

theorem step125722 : Forces 14 118 13 [1,6,0,11,0,9,8,10,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125723 : Forces 14 118 13 [1,6,0,11,0,9,8,10,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77611 : Forces 14 118 12 [1,6,0,11,0,9,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125720⟩, True.intro⟩, step125721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125722⟩, step125723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77612 : Forces 14 118 12 [1,6,0,0,11,9,8,10,4,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step77613 : Forces 14 118 12 [1,6,0,0,0,9,8,10,4,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step77614 : Forces 14 118 12 [1,6,0,0,0,9,8,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40403 : Forces 14 118 11 [1,6,0,0,0,9,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77610⟩, step77611⟩, step77612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77613⟩, step77614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40404 : Forces 14 118 11 [1,6,0,0,0,9,8,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step77615 : Forces 14 118 12 [1,6,0,0,0,9,8,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step77616 : Forces 14 118 12 [1,6,11,0,0,9,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125724 : Forces 14 118 13 [1,6,0,11,0,9,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step172066 : Forces 14 118 15 [1,6,12,11,0,9,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step172067 : Forces 14 118 15 [1,6,12,11,14,9,8,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step172068 : Forces 14 118 15 [1,6,12,11,0,9,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step172069 : Forces 14 118 15 [1,6,12,11,0,9,8,0,4,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step157160 : Forces 14 118 14 [1,6,12,11,0,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172067⟩, True.intro⟩, True.intro⟩, step172068⟩, True.intro⟩, step172069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125725 : Forces 14 118 13 [1,6,12,11,0,9,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157160
  decide +kernel

theorem step172070 : Forces 14 118 15 [1,6,0,11,12,9,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172071 : Forces 14 118 15 [1,6,14,11,12,9,8,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step184465 : Forces 14 118 17 [1,6,0,11,12,9,8,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184466 : Forces 14 118 17 [1,6,16,11,12,9,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step184467 : Forces 14 118 17 [1,6,0,11,12,9,8,14,4,16,10,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180036 : Forces 14 118 16 [1,6,0,11,12,9,8,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172072 : Forces 14 118 15 [1,6,0,11,12,9,8,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180036
  decide +kernel

theorem step172073 : Forces 14 118 15 [1,6,0,11,12,9,8,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157161 : Forces 14 118 14 [1,6,0,11,12,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172072⟩, True.intro⟩, step172073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125726 : Forces 14 118 13 [1,6,0,11,12,9,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157161
  decide +kernel

theorem step125727 : Forces 14 118 13 [1,6,0,11,0,9,8,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9229481e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step125728 : Forces 14 118 13 [1,6,0,11,0,9,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77617 : Forces 14 118 12 [1,6,0,11,0,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125725⟩, True.intro⟩, step125726⟩, True.intro⟩, True.intro⟩, step125727⟩, True.intro⟩, step125728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125729 : Forces 14 118 13 [1,6,0,0,11,9,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step172074 : Forces 14 118 15 [1,6,12,0,11,9,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184468 : Forces 14 118 17 [1,6,12,14,11,9,8,0,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184469 : Forces 14 118 17 [1,6,12,14,11,9,8,16,4,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step184470 : Forces 14 118 17 [1,6,12,14,11,9,8,0,4,16,10,3,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step180037 : Forces 14 118 16 [1,6,12,14,11,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184469⟩, True.intro⟩, step184470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172075 : Forces 14 118 15 [1,6,12,14,11,9,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180037
  decide +kernel

theorem step172076 : Forces 14 118 15 [1,6,12,0,11,9,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step172077 : Forces 14 118 15 [1,6,12,0,11,9,8,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step157162 : Forces 14 118 14 [1,6,12,0,11,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172076⟩, True.intro⟩, step172077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125730 : Forces 14 118 13 [1,6,12,0,11,9,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157162
  decide +kernel

theorem step172078 : Forces 14 118 15 [1,6,0,12,11,9,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172079 : Forces 14 118 15 [1,6,14,12,11,9,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step184471 : Forces 14 118 17 [1,6,0,12,11,9,8,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184472 : Forces 14 118 17 [1,6,16,12,11,9,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step184473 : Forces 14 118 17 [1,6,0,12,11,9,8,14,4,16,10,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180038 : Forces 14 118 16 [1,6,0,12,11,9,8,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172080 : Forces 14 118 15 [1,6,0,12,11,9,8,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180038
  decide +kernel

theorem step172081 : Forces 14 118 15 [1,6,0,12,11,9,8,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step157163 : Forces 14 118 14 [1,6,0,12,11,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172080⟩, True.intro⟩, step172081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125731 : Forces 14 118 13 [1,6,0,12,11,9,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157163
  decide +kernel

theorem step125732 : Forces 14 118 13 [1,6,0,0,11,9,8,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125733 : Forces 14 118 13 [1,6,0,0,11,9,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step77618 : Forces 14 118 12 [1,6,0,0,11,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125730⟩, step125731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125732⟩, True.intro⟩, step125733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77619 : Forces 14 118 12 [1,6,0,0,0,9,8,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77620 : Forces 14 118 12 [1,6,0,0,0,9,8,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40405 : Forces 14 118 11 [1,6,0,0,0,9,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77616⟩, step77617⟩, step77618⟩, True.intro⟩, True.intro⟩, step77619⟩, True.intro⟩, step77620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21639 : Forces 14 118 10 [1,6,0,0,0,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40400⟩, step40401⟩, step40402⟩, True.intro⟩, True.intro⟩, step40403⟩, True.intro⟩, step40404⟩, step40405⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
