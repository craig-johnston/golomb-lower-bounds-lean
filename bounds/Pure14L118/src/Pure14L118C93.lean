import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13175 : Forces 14 118 10 [1,7,6,0,4,0,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c831478c41852082902),(2,p 0x1b6d555344731468841842082102),(2,p 0x1b5534d13c63142108)] ?_
  decide +kernel

theorem step13176 : Forces 14 118 10 [1,7,6,9,4,0,0,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step13177 : Forces 14 118 10 [1,7,6,0,4,9,0,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step24817 : Forces 14 118 11 [1,7,6,0,4,0,9,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step24818 : Forces 14 118 11 [1,7,6,10,4,0,9,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step24819 : Forces 14 118 11 [1,7,6,0,4,10,9,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step46032 : Forces 14 118 12 [1,7,6,0,4,0,9,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46033 : Forces 14 118 12 [1,7,6,11,4,0,9,10,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step46034 : Forces 14 118 12 [1,7,6,0,4,11,9,10,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xdb6a94940949c68c41852082902),(4,p 0xbaa4a52)] ?_
  decide +kernel

theorem step84657 : Forces 14 118 13 [1,7,6,0,4,0,9,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84658 : Forces 14 118 13 [1,7,6,12,4,0,9,10,11,0,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step84659 : Forces 14 118 13 [1,7,6,0,4,12,9,10,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173447 : Forces 14 118 16 [1,7,6,0,4,0,9,10,11,12,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173448 : Forces 14 118 16 [1,7,6,15,4,0,9,10,11,12,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step173449 : Forces 14 118 16 [1,7,6,0,4,15,9,10,11,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step173450 : Forces 14 118 16 [1,7,6,0,4,0,9,10,11,12,15,2,3] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step160199 : Forces 14 118 15 [1,7,6,0,4,0,9,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step173447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173448⟩, True.intro⟩, step173449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131918 : Forces 14 118 14 [1,7,6,0,4,0,9,10,11,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160199
  decide +kernel

theorem step84660 : Forces 14 118 13 [1,7,6,0,4,0,9,10,11,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131918
  decide +kernel

theorem step84661 : Forces 14 118 13 [1,7,6,0,4,0,9,10,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46035 : Forces 14 118 12 [1,7,6,0,4,0,9,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84658⟩, True.intro⟩, step84659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84660⟩, step84661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84662 : Forces 14 118 13 [1,7,6,0,4,0,9,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84663 : Forces 14 118 13 [1,7,6,12,4,0,9,10,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84664 : Forces 14 118 13 [1,7,6,0,4,12,9,10,0,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step173451 : Forces 14 118 16 [1,7,6,0,4,0,9,10,12,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173452 : Forces 14 118 16 [1,7,6,15,4,0,9,10,12,11,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step173453 : Forces 14 118 16 [1,7,6,0,4,15,9,10,12,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step173454 : Forces 14 118 16 [1,7,6,0,4,0,9,10,12,11,15,2,3] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step160200 : Forces 14 118 15 [1,7,6,0,4,0,9,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step173451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173452⟩, True.intro⟩, step173453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131919 : Forces 14 118 14 [1,7,6,0,4,0,9,10,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160200
  decide +kernel

theorem step84665 : Forces 14 118 13 [1,7,6,0,4,0,9,10,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131919
  decide +kernel

theorem step84666 : Forces 14 118 13 [1,7,6,0,4,0,9,10,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46036 : Forces 14 118 12 [1,7,6,0,4,0,9,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84663⟩, True.intro⟩, step84664⟩, True.intro⟩, True.intro⟩, step84665⟩, True.intro⟩, step84666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46037 : Forces 14 118 12 [1,7,6,0,4,0,9,10,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24820 : Forces 14 118 11 [1,7,6,0,4,0,9,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46033⟩, True.intro⟩, step46034⟩, True.intro⟩, True.intro⟩, step46035⟩, step46036⟩, step46037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46038 : Forces 14 118 12 [1,7,6,0,4,0,9,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46039 : Forces 14 118 12 [1,7,6,11,4,0,9,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step46040 : Forces 14 118 12 [1,7,6,0,4,11,9,0,10,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step84667 : Forces 14 118 13 [1,7,6,0,4,0,9,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84668 : Forces 14 118 13 [1,7,6,12,4,0,9,11,10,0,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step84669 : Forces 14 118 13 [1,7,6,0,4,12,9,11,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173455 : Forces 14 118 16 [1,7,6,0,4,0,9,11,10,12,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173456 : Forces 14 118 16 [1,7,6,15,4,0,9,11,10,12,0,2,3] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step180554 : Forces 14 118 17 [1,7,6,0,4,15,9,11,10,12,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180555 : Forces 14 118 17 [1,7,6,16,4,15,9,11,10,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step180556 : Forces 14 118 17 [1,7,6,0,4,15,9,11,10,12,16,2,3] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step173457 : Forces 14 118 16 [1,7,6,0,4,15,9,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step180554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173458 : Forces 14 118 16 [1,7,6,0,4,0,9,11,10,12,15,2,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step160201 : Forces 14 118 15 [1,7,6,0,4,0,9,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step173455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173456⟩, True.intro⟩, step173457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131920 : Forces 14 118 14 [1,7,6,0,4,0,9,11,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160201
  decide +kernel

theorem step84670 : Forces 14 118 13 [1,7,6,0,4,0,9,11,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131920
  decide +kernel

theorem step84671 : Forces 14 118 13 [1,7,6,0,4,0,9,11,10,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46041 : Forces 14 118 12 [1,7,6,0,4,0,9,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84668⟩, True.intro⟩, step84669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84670⟩, step84671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46042 : Forces 14 118 12 [1,7,6,0,4,0,9,0,10,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step46043 : Forces 14 118 12 [1,7,6,0,4,0,9,0,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24821 : Forces 14 118 11 [1,7,6,0,4,0,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46039⟩, True.intro⟩, step46040⟩, True.intro⟩, step46041⟩, True.intro⟩, step46042⟩, step46043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46044 : Forces 14 118 12 [1,7,6,0,4,0,9,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46045 : Forces 14 118 12 [1,7,6,11,4,0,9,0,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step46046 : Forces 14 118 12 [1,7,6,0,4,11,9,0,0,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad46d5290712830841478c41852082902),(1,p 0x316b264210)] ?_
  decide +kernel

theorem step84672 : Forces 14 118 13 [1,7,6,0,4,0,9,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84673 : Forces 14 118 13 [1,7,6,12,4,0,9,11,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84674 : Forces 14 118 13 [1,7,6,0,4,12,9,11,0,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step84675 : Forces 14 118 13 [1,7,6,0,4,0,9,11,12,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step84676 : Forces 14 118 13 [1,7,6,0,4,0,9,11,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46047 : Forces 14 118 12 [1,7,6,0,4,0,9,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84673⟩, True.intro⟩, step84674⟩, True.intro⟩, True.intro⟩, step84675⟩, True.intro⟩, step84676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46048 : Forces 14 118 12 [1,7,6,0,4,0,9,0,11,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step46049 : Forces 14 118 12 [1,7,6,0,4,0,9,0,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24822 : Forces 14 118 11 [1,7,6,0,4,0,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46045⟩, True.intro⟩, step46046⟩, True.intro⟩, step46047⟩, step46048⟩, True.intro⟩, step46049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24823 : Forces 14 118 11 [1,7,6,0,4,0,9,0,0,0,10,2,3] [] Required := by
  refine priced 10002 [(690,p 0x36caa4a0e44831468a41852082902),(689,p 0xdaa990838f1cc5162106),(345,p 0x2a9a6420e3c63142908),(345,p 0x2a9a6420e3463142908),(345,p 0x2a9a6420e3463142108)] ?_
  decide +kernel

theorem step13178 : Forces 14 118 10 [1,7,6,0,4,0,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24818⟩, True.intro⟩, step24819⟩, True.intro⟩, step24820⟩, step24821⟩, step24822⟩, step24823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24824 : Forces 14 118 11 [1,7,6,0,4,0,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24825 : Forces 14 118 11 [1,7,6,10,4,0,0,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step24826 : Forces 14 118 11 [1,7,6,0,4,10,0,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step46050 : Forces 14 118 12 [1,7,6,0,4,0,10,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46051 : Forces 14 118 12 [1,7,6,11,4,0,10,9,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step46052 : Forces 14 118 12 [1,7,6,0,4,11,10,9,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xdb6a94940949c68c41852082902),(4,p 0xbaa4a52)] ?_
  decide +kernel

theorem step84677 : Forces 14 118 13 [1,7,6,0,4,0,10,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84678 : Forces 14 118 13 [1,7,6,12,4,0,10,9,11,0,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step84679 : Forces 14 118 13 [1,7,6,0,4,12,10,9,11,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step173459 : Forces 14 118 16 [1,7,6,0,4,0,10,9,11,12,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173460 : Forces 14 118 16 [1,7,6,15,4,0,10,9,11,12,0,2,3] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step173461 : Forces 14 118 16 [1,7,6,0,4,15,10,9,11,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step173462 : Forces 14 118 16 [1,7,6,0,4,0,10,9,11,12,15,2,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step160202 : Forces 14 118 15 [1,7,6,0,4,0,10,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step173459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173460⟩, True.intro⟩, step173461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131921 : Forces 14 118 14 [1,7,6,0,4,0,10,9,11,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160202
  decide +kernel

theorem step84680 : Forces 14 118 13 [1,7,6,0,4,0,10,9,11,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131921
  decide +kernel

theorem step84681 : Forces 14 118 13 [1,7,6,0,4,0,10,9,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46053 : Forces 14 118 12 [1,7,6,0,4,0,10,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84678⟩, True.intro⟩, step84679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84680⟩, step84681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84682 : Forces 14 118 13 [1,7,6,0,4,0,10,9,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84683 : Forces 14 118 13 [1,7,6,12,4,0,10,9,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84684 : Forces 14 118 13 [1,7,6,0,4,12,10,9,0,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step173463 : Forces 14 118 16 [1,7,6,0,4,0,10,9,12,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173464 : Forces 14 118 16 [1,7,6,15,4,0,10,9,12,11,0,2,3] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step173465 : Forces 14 118 16 [1,7,6,0,4,15,10,9,12,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step173466 : Forces 14 118 16 [1,7,6,0,4,0,10,9,12,11,15,2,3] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step160203 : Forces 14 118 15 [1,7,6,0,4,0,10,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step173463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173464⟩, True.intro⟩, step173465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131922 : Forces 14 118 14 [1,7,6,0,4,0,10,9,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160203
  decide +kernel

theorem step84685 : Forces 14 118 13 [1,7,6,0,4,0,10,9,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131922
  decide +kernel

theorem step84686 : Forces 14 118 13 [1,7,6,0,4,0,10,9,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46054 : Forces 14 118 12 [1,7,6,0,4,0,10,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84683⟩, True.intro⟩, step84684⟩, True.intro⟩, True.intro⟩, step84685⟩, True.intro⟩, step84686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46055 : Forces 14 118 12 [1,7,6,0,4,0,10,9,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24827 : Forces 14 118 11 [1,7,6,0,4,0,10,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46051⟩, True.intro⟩, step46052⟩, True.intro⟩, True.intro⟩, step46053⟩, step46054⟩, step46055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46056 : Forces 14 118 12 [1,7,6,0,4,0,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step46057 : Forces 14 118 12 [1,7,6,11,4,0,0,9,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step46058 : Forces 14 118 12 [1,7,6,0,4,11,0,9,10,0,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48c520a92730939478c41862083102),(357,p 0x1b54a52488e73073942908),(536,p 0x64a52839ce),(179,p 0xa52839ce)] ?_
  decide +kernel

theorem step84687 : Forces 14 118 13 [1,7,6,0,4,0,11,9,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84688 : Forces 14 118 13 [1,7,6,12,4,0,11,9,10,0,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step173467 : Forces 14 118 16 [1,7,6,0,4,12,11,9,10,0,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step173468 : Forces 14 118 16 [1,7,6,15,4,12,11,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step184844 : Forces 14 118 18 [1,7,6,0,4,12,11,9,10,15,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184845 : Forces 14 118 18 [1,7,6,17,4,12,11,9,10,15,0,2,3] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step184846 : Forces 14 118 18 [1,7,6,0,4,12,11,9,10,15,17,2,3] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step180557 : Forces 14 118 17 [1,7,6,0,4,12,11,9,10,15,0,2,3] [] Required := by
  refine splitGap ?_ step184844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173469 : Forces 14 118 16 [1,7,6,0,4,12,11,9,10,15,0,2,3] [] Required := by
  refine advance 4 6 ?_ step180557
  decide +kernel

theorem step173470 : Forces 14 118 16 [1,7,6,0,4,12,11,9,10,0,15,2,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step160204 : Forces 14 118 15 [1,7,6,0,4,12,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step173467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173469⟩, step173470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131923 : Forces 14 118 14 [1,7,6,0,4,12,11,9,10,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160204
  decide +kernel

theorem step84689 : Forces 14 118 13 [1,7,6,0,4,12,11,9,10,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131923
  decide +kernel

theorem step173471 : Forces 14 118 16 [1,7,6,0,4,0,11,9,10,12,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173472 : Forces 14 118 16 [1,7,6,15,4,0,11,9,10,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step173473 : Forces 14 118 16 [1,7,6,0,4,15,11,9,10,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step173474 : Forces 14 118 16 [1,7,6,0,4,0,11,9,10,12,15,2,3] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step160205 : Forces 14 118 15 [1,7,6,0,4,0,11,9,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step173471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173472⟩, True.intro⟩, step173473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131924 : Forces 14 118 14 [1,7,6,0,4,0,11,9,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160205
  decide +kernel

theorem step84690 : Forces 14 118 13 [1,7,6,0,4,0,11,9,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step131924
  decide +kernel

theorem step84691 : Forces 14 118 13 [1,7,6,0,4,0,11,9,10,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46059 : Forces 14 118 12 [1,7,6,0,4,0,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84688⟩, True.intro⟩, step84689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84690⟩, step84691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46060 : Forces 14 118 12 [1,7,6,0,4,0,0,9,10,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step46061 : Forces 14 118 12 [1,7,6,0,4,0,0,9,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24828 : Forces 14 118 11 [1,7,6,0,4,0,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46057⟩, True.intro⟩, step46058⟩, step46059⟩, True.intro⟩, True.intro⟩, step46060⟩, step46061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46062 : Forces 14 118 12 [1,7,6,0,4,0,0,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46063 : Forces 14 118 12 [1,7,6,11,4,0,0,9,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step46064 : Forces 14 118 12 [1,7,6,0,4,11,0,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x366ad464a4a0990730839468a41852082902),(556,p 0x18b5894a439ce),(1666,p 0x94a439ce)] ?_
  decide +kernel

theorem step84692 : Forces 14 118 13 [1,7,6,0,4,0,11,9,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84693 : Forces 14 118 13 [1,7,6,12,4,0,11,9,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84694 : Forces 14 118 13 [1,7,6,0,4,12,11,9,0,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step84695 : Forces 14 118 13 [1,7,6,0,4,0,11,9,12,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step84696 : Forces 14 118 13 [1,7,6,0,4,0,11,9,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46065 : Forces 14 118 12 [1,7,6,0,4,0,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84693⟩, True.intro⟩, step84694⟩, True.intro⟩, True.intro⟩, step84695⟩, True.intro⟩, step84696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46066 : Forces 14 118 12 [1,7,6,0,4,0,0,9,11,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step46067 : Forces 14 118 12 [1,7,6,0,4,0,0,9,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24829 : Forces 14 118 11 [1,7,6,0,4,0,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46063⟩, True.intro⟩, step46064⟩, step46065⟩, True.intro⟩, step46066⟩, True.intro⟩, step46067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24830 : Forces 14 118 11 [1,7,6,0,4,0,0,9,0,0,10,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step13179 : Forces 14 118 10 [1,7,6,0,4,0,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24825⟩, True.intro⟩, step24826⟩, step24827⟩, True.intro⟩, step24828⟩, step24829⟩, step24830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24831 : Forces 14 118 11 [1,7,6,0,4,0,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step24832 : Forces 14 118 11 [1,7,6,10,4,0,0,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step24833 : Forces 14 118 11 [1,7,6,0,4,10,0,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step46068 : Forces 14 118 12 [1,7,6,0,4,0,10,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46069 : Forces 14 118 12 [1,7,6,11,4,0,10,0,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step46070 : Forces 14 118 12 [1,7,6,0,4,11,10,0,9,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa495290712830841478c41852082902),(769,p 0x36a94a4932107122106),(385,p 0x64a5284210),(385,p 0xa5284210)] ?_
  decide +kernel

theorem step84697 : Forces 14 118 13 [1,7,6,0,4,0,10,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84698 : Forces 14 118 13 [1,7,6,12,4,0,10,11,9,0,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step84699 : Forces 14 118 13 [1,7,6,0,4,12,10,11,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step84700 : Forces 14 118 13 [1,7,6,0,4,0,10,11,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84701 : Forces 14 118 13 [1,7,6,0,4,0,10,11,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46071 : Forces 14 118 12 [1,7,6,0,4,0,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84698⟩, True.intro⟩, step84699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84700⟩, step84701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46072 : Forces 14 118 12 [1,7,6,0,4,0,10,0,9,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step46073 : Forces 14 118 12 [1,7,6,0,4,0,10,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24834 : Forces 14 118 11 [1,7,6,0,4,0,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46069⟩, True.intro⟩, step46070⟩, True.intro⟩, step46071⟩, True.intro⟩, step46072⟩, step46073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46074 : Forces 14 118 12 [1,7,6,0,4,0,0,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step46075 : Forces 14 118 12 [1,7,6,11,4,0,0,10,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step46076 : Forces 14 118 12 [1,7,6,0,4,11,0,10,9,0,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48c520a92730939478c41862083102),(357,p 0x1b54a52488e73073942908),(536,p 0x64a52839ce),(179,p 0xa52839ce)] ?_
  decide +kernel

theorem step84702 : Forces 14 118 13 [1,7,6,0,4,0,11,10,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84703 : Forces 14 118 13 [1,7,6,12,4,0,11,10,9,0,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step84704 : Forces 14 118 13 [1,7,6,0,4,12,11,10,9,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6db354916a40a51c78c41862083102),(1,p 0x6d52949162106),(3,p 0x2e5294)] ?_
  decide +kernel

theorem step84705 : Forces 14 118 13 [1,7,6,0,4,0,11,10,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step84706 : Forces 14 118 13 [1,7,6,0,4,0,11,10,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step46077 : Forces 14 118 12 [1,7,6,0,4,0,11,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step84702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84703⟩, True.intro⟩, step84704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84705⟩, step84706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46078 : Forces 14 118 12 [1,7,6,0,4,0,0,10,9,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step46079 : Forces 14 118 12 [1,7,6,0,4,0,0,10,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24835 : Forces 14 118 11 [1,7,6,0,4,0,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46075⟩, True.intro⟩, step46076⟩, step46077⟩, True.intro⟩, True.intro⟩, step46078⟩, step46079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24836 : Forces 14 118 11 [1,7,6,0,4,0,0,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255544831468a41852082902),(1,p 0x2279a318a)] ?_
  decide +kernel

theorem step24837 : Forces 14 118 11 [1,7,6,0,4,0,0,0,9,0,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x366a9255344831468a41852082902),(2,p 0x14a5113c63182108),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step13180 : Forces 14 118 10 [1,7,6,0,4,0,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24832⟩, True.intro⟩, step24833⟩, step24834⟩, step24835⟩, True.intro⟩, step24836⟩, step24837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13181 : Forces 14 118 10 [1,7,6,0,4,0,0,0,0,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab51955344831468a41852082902),(1,p 0x2d6b2689e318c),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step13182 : Forces 14 118 10 [1,7,6,0,4,0,0,0,0,0,9,2,3] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step6235 : Forces 14 118 9 [1,7,6,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13176⟩, True.intro⟩, step13177⟩, step13178⟩, step13179⟩, step13180⟩, step13181⟩, step13182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2648 : Forces 14 118 8 [1,7,6,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6235
  decide +kernel

theorem step2649 : Forces 14 118 8 [1,0,6,7,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c8314398818c3162882),(2,p 0xdb6aaa9a2398a18c4122082),(2,p 0x6d54d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2650 : Forces 14 118 8 [1,0,6,0,4,7,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(269,p 0x1b6db6d528e61272911c831a3082),(337,p 0x1b6db65524e612728f1c831a3082),(17,p 0x1b6d955320e610728d1883162882),(17,p 0x1b6d54d120e610728b14830e1882),(252,p 0x1b6d54d120e60e728b14830e1882),(657,p 0x6554d11ce70e1882),(50,p 0x14a5111ce70a1082)] ?_
  decide +kernel

end Pure14L118
