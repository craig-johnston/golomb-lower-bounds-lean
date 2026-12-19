import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37976 : Forces 14 118 11 [1,6,9,0,4,0,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step37977 : Forces 14 118 11 [1,6,9,10,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step71748 : Forces 14 118 12 [1,6,9,0,4,10,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step71749 : Forces 14 118 12 [1,6,9,11,4,10,0,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step118611 : Forces 14 118 13 [1,6,9,0,4,10,11,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step118612 : Forces 14 118 13 [1,6,9,12,4,10,11,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step153118 : Forces 14 118 14 [1,6,9,0,4,10,11,12,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153119 : Forces 14 118 14 [1,6,9,13,4,10,11,12,8,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step153120 : Forces 14 118 14 [1,6,9,0,4,10,11,12,8,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step153121 : Forces 14 118 14 [1,6,9,0,4,10,11,12,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118613 : Forces 14 118 13 [1,6,9,0,4,10,11,12,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step153118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153120⟩, step153121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153122 : Forces 14 118 14 [1,6,9,0,4,10,11,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153123 : Forces 14 118 14 [1,6,9,13,4,10,11,0,8,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step153124 : Forces 14 118 14 [1,6,9,0,4,10,11,13,8,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step153125 : Forces 14 118 14 [1,6,9,0,4,10,11,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118614 : Forces 14 118 13 [1,6,9,0,4,10,11,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step153122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153124⟩, True.intro⟩, True.intro⟩, step153125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118615 : Forces 14 118 13 [1,6,9,0,4,10,11,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71750 : Forces 14 118 12 [1,6,9,0,4,10,11,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118613⟩, True.intro⟩, step118614⟩, step118615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118616 : Forces 14 118 13 [1,6,9,0,4,10,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step118617 : Forces 14 118 13 [1,6,9,12,4,10,0,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153126 : Forces 14 118 14 [1,6,9,0,4,10,12,11,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153127 : Forces 14 118 14 [1,6,9,13,4,10,12,11,8,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step185922 : Forces 14 118 18 [1,6,9,0,4,10,12,11,8,13,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185923 : Forces 14 118 18 [1,6,9,17,4,10,12,11,8,13,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185924 : Forces 14 118 18 [1,6,9,0,4,10,12,11,8,13,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183883 : Forces 14 118 17 [1,6,9,0,4,10,12,11,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step185922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178725 : Forces 14 118 16 [1,6,9,0,4,10,12,11,8,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183883
  decide +kernel

theorem step169902 : Forces 14 118 15 [1,6,9,0,4,10,12,11,8,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178725
  decide +kernel

theorem step153128 : Forces 14 118 14 [1,6,9,0,4,10,12,11,8,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169902
  decide +kernel

theorem step153129 : Forces 14 118 14 [1,6,9,0,4,10,12,11,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118618 : Forces 14 118 13 [1,6,9,0,4,10,12,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step153126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153128⟩, step153129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153130 : Forces 14 118 14 [1,6,9,0,4,10,0,11,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153131 : Forces 14 118 14 [1,6,9,13,4,10,0,11,8,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step185925 : Forces 14 118 18 [1,6,9,0,4,10,13,11,8,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185926 : Forces 14 118 18 [1,6,9,17,4,10,13,11,8,12,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step185927 : Forces 14 118 18 [1,6,9,0,4,10,13,11,8,12,17,3,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step183884 : Forces 14 118 17 [1,6,9,0,4,10,13,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step185925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178726 : Forces 14 118 16 [1,6,9,0,4,10,13,11,8,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183884
  decide +kernel

theorem step169903 : Forces 14 118 15 [1,6,9,0,4,10,13,11,8,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178726
  decide +kernel

theorem step153132 : Forces 14 118 14 [1,6,9,0,4,10,13,11,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169903
  decide +kernel

theorem step153133 : Forces 14 118 14 [1,6,9,0,4,10,0,11,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118619 : Forces 14 118 13 [1,6,9,0,4,10,0,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step153130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153131⟩, True.intro⟩, True.intro⟩, step153132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118620 : Forces 14 118 13 [1,6,9,0,4,10,0,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71751 : Forces 14 118 12 [1,6,9,0,4,10,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118617⟩, True.intro⟩, True.intro⟩, step118618⟩, True.intro⟩, True.intro⟩, step118619⟩, step118620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118621 : Forces 14 118 13 [1,6,9,0,4,10,0,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step118622 : Forces 14 118 13 [1,6,9,12,4,10,0,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153134 : Forces 14 118 14 [1,6,9,0,4,10,12,0,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153135 : Forces 14 118 14 [1,6,9,13,4,10,12,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step185928 : Forces 14 118 18 [1,6,9,0,4,10,12,13,8,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185929 : Forces 14 118 18 [1,6,9,17,4,10,12,13,8,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step185930 : Forces 14 118 18 [1,6,9,0,4,10,12,13,8,11,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183885 : Forces 14 118 17 [1,6,9,0,4,10,12,13,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step185928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178727 : Forces 14 118 16 [1,6,9,0,4,10,12,13,8,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183885
  decide +kernel

theorem step169904 : Forces 14 118 15 [1,6,9,0,4,10,12,13,8,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178727
  decide +kernel

theorem step153136 : Forces 14 118 14 [1,6,9,0,4,10,12,13,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169904
  decide +kernel

theorem step153137 : Forces 14 118 14 [1,6,9,0,4,10,12,0,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118623 : Forces 14 118 13 [1,6,9,0,4,10,12,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step153134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153136⟩, True.intro⟩, True.intro⟩, step153137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153138 : Forces 14 118 14 [1,6,9,0,4,10,0,12,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153139 : Forces 14 118 14 [1,6,9,13,4,10,0,12,8,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step185931 : Forces 14 118 18 [1,6,9,0,4,10,13,12,8,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185932 : Forces 14 118 18 [1,6,9,17,4,10,13,12,8,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step185933 : Forces 14 118 18 [1,6,9,0,4,10,13,12,8,11,17,3,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step183886 : Forces 14 118 17 [1,6,9,0,4,10,13,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step185931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178728 : Forces 14 118 16 [1,6,9,0,4,10,13,12,8,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183886
  decide +kernel

theorem step169905 : Forces 14 118 15 [1,6,9,0,4,10,13,12,8,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178728
  decide +kernel

theorem step153140 : Forces 14 118 14 [1,6,9,0,4,10,13,12,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169905
  decide +kernel

theorem step153141 : Forces 14 118 14 [1,6,9,0,4,10,0,12,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118624 : Forces 14 118 13 [1,6,9,0,4,10,0,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step153138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153139⟩, True.intro⟩, True.intro⟩, step153140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118625 : Forces 14 118 13 [1,6,9,0,4,10,0,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71752 : Forces 14 118 12 [1,6,9,0,4,10,0,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step118621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118622⟩, True.intro⟩, True.intro⟩, step118623⟩, step118624⟩, True.intro⟩, True.intro⟩, step118625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71753 : Forces 14 118 12 [1,6,9,0,4,10,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37978 : Forces 14 118 11 [1,6,9,0,4,10,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71749⟩, True.intro⟩, True.intro⟩, step71750⟩, step71751⟩, True.intro⟩, step71752⟩, step71753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71754 : Forces 14 118 12 [1,6,9,0,4,0,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step71755 : Forces 14 118 12 [1,6,9,11,4,0,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71756 : Forces 14 118 12 [1,6,9,0,4,11,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118626 : Forces 14 118 13 [1,6,9,0,4,0,10,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118627 : Forces 14 118 13 [1,6,9,12,4,0,10,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step118628 : Forces 14 118 13 [1,6,9,0,4,12,10,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153142 : Forces 14 118 14 [1,6,9,0,4,0,10,11,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153143 : Forces 14 118 14 [1,6,9,13,4,0,10,11,8,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step169906 : Forces 14 118 15 [1,6,9,0,4,13,10,11,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169907 : Forces 14 118 15 [1,6,9,14,4,13,10,11,8,12,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step169908 : Forces 14 118 15 [1,6,9,0,4,13,10,11,8,12,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153144 : Forces 14 118 14 [1,6,9,0,4,13,10,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step169906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153145 : Forces 14 118 14 [1,6,9,0,4,0,10,11,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118629 : Forces 14 118 13 [1,6,9,0,4,0,10,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step153142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153143⟩, True.intro⟩, step153144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118630 : Forces 14 118 13 [1,6,9,0,4,0,10,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71757 : Forces 14 118 12 [1,6,9,0,4,0,10,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118627⟩, True.intro⟩, step118628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118629⟩, step118630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118631 : Forces 14 118 13 [1,6,9,0,4,0,10,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118632 : Forces 14 118 13 [1,6,9,12,4,0,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118633 : Forces 14 118 13 [1,6,9,0,4,12,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153146 : Forces 14 118 14 [1,6,9,0,4,0,10,12,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153147 : Forces 14 118 14 [1,6,9,13,4,0,10,12,8,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step169909 : Forces 14 118 15 [1,6,9,0,4,13,10,12,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169910 : Forces 14 118 15 [1,6,9,14,4,13,10,12,8,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step169911 : Forces 14 118 15 [1,6,9,0,4,13,10,12,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153148 : Forces 14 118 14 [1,6,9,0,4,13,10,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step169909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153149 : Forces 14 118 14 [1,6,9,0,4,0,10,12,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118634 : Forces 14 118 13 [1,6,9,0,4,0,10,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step153146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153147⟩, True.intro⟩, step153148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118635 : Forces 14 118 13 [1,6,9,0,4,0,10,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71758 : Forces 14 118 12 [1,6,9,0,4,0,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step118631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118632⟩, True.intro⟩, step118633⟩, True.intro⟩, step118634⟩, True.intro⟩, True.intro⟩, step118635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71759 : Forces 14 118 12 [1,6,9,0,4,0,10,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37979 : Forces 14 118 11 [1,6,9,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71755⟩, True.intro⟩, step71756⟩, True.intro⟩, step71757⟩, True.intro⟩, step71758⟩, step71759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71760 : Forces 14 118 12 [1,6,9,0,4,0,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step71761 : Forces 14 118 12 [1,6,9,11,4,0,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71762 : Forces 14 118 12 [1,6,9,0,4,11,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118636 : Forces 14 118 13 [1,6,9,0,4,0,11,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118637 : Forces 14 118 13 [1,6,9,12,4,0,11,10,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step118638 : Forces 14 118 13 [1,6,9,0,4,12,11,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153150 : Forces 14 118 14 [1,6,9,0,4,0,11,10,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153151 : Forces 14 118 14 [1,6,9,13,4,0,11,10,8,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step169912 : Forces 14 118 15 [1,6,9,0,4,13,11,10,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169913 : Forces 14 118 15 [1,6,9,14,4,13,11,10,8,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step169914 : Forces 14 118 15 [1,6,9,0,4,13,11,10,8,12,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step153152 : Forces 14 118 14 [1,6,9,0,4,13,11,10,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step169912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153153 : Forces 14 118 14 [1,6,9,0,4,0,11,10,8,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step118639 : Forces 14 118 13 [1,6,9,0,4,0,11,10,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step153150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153151⟩, True.intro⟩, step153152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118640 : Forces 14 118 13 [1,6,9,0,4,0,11,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71763 : Forces 14 118 12 [1,6,9,0,4,0,11,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118637⟩, True.intro⟩, step118638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118639⟩, step118640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118641 : Forces 14 118 13 [1,6,9,0,4,0,0,10,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118642 : Forces 14 118 13 [1,6,9,12,4,0,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118643 : Forces 14 118 13 [1,6,9,0,4,12,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153154 : Forces 14 118 14 [1,6,9,0,4,0,12,10,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153155 : Forces 14 118 14 [1,6,9,13,4,0,12,10,8,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153156 : Forces 14 118 14 [1,6,9,0,4,13,12,10,8,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step153157 : Forces 14 118 14 [1,6,9,0,4,0,12,10,8,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step118644 : Forces 14 118 13 [1,6,9,0,4,0,12,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step153154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153155⟩, True.intro⟩, step153156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118645 : Forces 14 118 13 [1,6,9,0,4,0,0,10,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71764 : Forces 14 118 12 [1,6,9,0,4,0,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step118641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118642⟩, True.intro⟩, step118643⟩, step118644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71765 : Forces 14 118 12 [1,6,9,0,4,0,0,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37980 : Forces 14 118 11 [1,6,9,0,4,0,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71761⟩, True.intro⟩, step71762⟩, step71763⟩, True.intro⟩, True.intro⟩, step71764⟩, step71765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71766 : Forces 14 118 12 [1,6,9,0,4,0,0,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step71767 : Forces 14 118 12 [1,6,9,11,4,0,0,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71768 : Forces 14 118 12 [1,6,9,0,4,11,0,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118646 : Forces 14 118 13 [1,6,9,0,4,0,11,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118647 : Forces 14 118 13 [1,6,9,12,4,0,11,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118648 : Forces 14 118 13 [1,6,9,0,4,12,11,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153158 : Forces 14 118 14 [1,6,9,0,4,0,11,12,8,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153159 : Forces 14 118 14 [1,6,9,13,4,0,11,12,8,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step169915 : Forces 14 118 15 [1,6,9,0,4,13,11,12,8,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169916 : Forces 14 118 15 [1,6,9,14,4,13,11,12,8,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169917 : Forces 14 118 15 [1,6,9,0,4,13,11,12,8,10,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step153160 : Forces 14 118 14 [1,6,9,0,4,13,11,12,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step169915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153161 : Forces 14 118 14 [1,6,9,0,4,0,11,12,8,10,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step118649 : Forces 14 118 13 [1,6,9,0,4,0,11,12,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step153158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153159⟩, True.intro⟩, step153160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118650 : Forces 14 118 13 [1,6,9,0,4,0,11,0,8,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71769 : Forces 14 118 12 [1,6,9,0,4,0,11,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step118646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118647⟩, True.intro⟩, step118648⟩, True.intro⟩, step118649⟩, True.intro⟩, True.intro⟩, step118650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118651 : Forces 14 118 13 [1,6,9,0,4,0,0,11,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118652 : Forces 14 118 13 [1,6,9,12,4,0,0,11,8,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118653 : Forces 14 118 13 [1,6,9,0,4,12,0,11,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153162 : Forces 14 118 14 [1,6,9,0,4,0,12,11,8,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153163 : Forces 14 118 14 [1,6,9,13,4,0,12,11,8,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153164 : Forces 14 118 14 [1,6,9,0,4,13,12,11,8,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step153165 : Forces 14 118 14 [1,6,9,0,4,0,12,11,8,10,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step118654 : Forces 14 118 13 [1,6,9,0,4,0,12,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step153162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153163⟩, True.intro⟩, step153164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118655 : Forces 14 118 13 [1,6,9,0,4,0,0,11,8,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71770 : Forces 14 118 12 [1,6,9,0,4,0,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step118651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118652⟩, True.intro⟩, step118653⟩, step118654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71771 : Forces 14 118 12 [1,6,9,0,4,0,0,0,8,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37981 : Forces 14 118 11 [1,6,9,0,4,0,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step71766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71767⟩, True.intro⟩, step71768⟩, step71769⟩, step71770⟩, True.intro⟩, True.intro⟩, step71771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37982 : Forces 14 118 11 [1,6,9,0,4,0,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20420 : Forces 14 118 10 [1,6,9,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37977⟩, True.intro⟩, step37978⟩, step37979⟩, step37980⟩, True.intro⟩, step37981⟩, step37982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20421 : Forces 14 118 10 [1,6,0,9,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xdb66a926d54c9314418834618830c2),(1,p 0xdb66a925534c8314398834518828c2),(2,p 0xdb66a9255344831439882c518828c2),(1,p 0x2d6b2239ce),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step37983 : Forces 14 118 11 [1,6,0,0,4,9,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step71772 : Forces 14 118 12 [1,6,10,0,4,9,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step71773 : Forces 14 118 12 [1,6,10,11,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step118656 : Forces 14 118 13 [1,6,10,0,4,9,11,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step118657 : Forces 14 118 13 [1,6,10,12,4,9,11,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118658 : Forces 14 118 13 [1,6,10,0,4,9,11,12,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118659 : Forces 14 118 13 [1,6,10,0,4,9,11,0,8,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118660 : Forces 14 118 13 [1,6,10,0,4,9,11,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71774 : Forces 14 118 12 [1,6,10,0,4,9,11,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118658⟩, True.intro⟩, step118659⟩, step118660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118661 : Forces 14 118 13 [1,6,10,0,4,9,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step118662 : Forces 14 118 13 [1,6,10,12,4,9,0,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169918 : Forces 14 118 15 [1,6,10,0,4,9,12,11,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step169919 : Forces 14 118 15 [1,6,10,14,4,9,12,11,8,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step178729 : Forces 14 118 16 [1,6,10,0,4,9,12,11,8,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178730 : Forces 14 118 16 [1,6,10,15,4,9,12,11,8,14,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178731 : Forces 14 118 16 [1,6,10,0,4,9,12,11,8,14,15,3,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step169920 : Forces 14 118 15 [1,6,10,0,4,9,12,11,8,14,0,3,2] [] Required := by
  refine splitGap ?_ step178729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169921 : Forces 14 118 15 [1,6,10,0,4,9,12,11,8,0,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153166 : Forces 14 118 14 [1,6,10,0,4,9,12,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step169918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169920⟩, step169921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118663 : Forces 14 118 13 [1,6,10,0,4,9,12,11,8,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153166
  decide +kernel

theorem step169922 : Forces 14 118 15 [1,6,10,0,4,9,0,11,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169923 : Forces 14 118 15 [1,6,10,14,4,9,0,11,8,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step178732 : Forces 14 118 16 [1,6,10,0,4,9,14,11,8,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178733 : Forces 14 118 16 [1,6,10,15,4,9,14,11,8,12,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step178734 : Forces 14 118 16 [1,6,10,0,4,9,14,11,8,12,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169924 : Forces 14 118 15 [1,6,10,0,4,9,14,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step178732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169925 : Forces 14 118 15 [1,6,10,0,4,9,0,11,8,12,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153167 : Forces 14 118 14 [1,6,10,0,4,9,0,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step169922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169923⟩, True.intro⟩, True.intro⟩, step169924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118664 : Forces 14 118 13 [1,6,10,0,4,9,0,11,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153167
  decide +kernel

theorem step118665 : Forces 14 118 13 [1,6,10,0,4,9,0,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71775 : Forces 14 118 12 [1,6,10,0,4,9,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118662⟩, True.intro⟩, True.intro⟩, step118663⟩, True.intro⟩, True.intro⟩, step118664⟩, step118665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118666 : Forces 14 118 13 [1,6,10,0,4,9,0,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step118667 : Forces 14 118 13 [1,6,10,12,4,9,0,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169926 : Forces 14 118 15 [1,6,10,0,4,9,12,0,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169927 : Forces 14 118 15 [1,6,10,14,4,9,12,0,8,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step178735 : Forces 14 118 16 [1,6,10,0,4,9,12,14,8,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178736 : Forces 14 118 16 [1,6,10,15,4,9,12,14,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178737 : Forces 14 118 16 [1,6,10,0,4,9,12,14,8,11,15,3,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step169928 : Forces 14 118 15 [1,6,10,0,4,9,12,14,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step178735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169929 : Forces 14 118 15 [1,6,10,0,4,9,12,0,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153168 : Forces 14 118 14 [1,6,10,0,4,9,12,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step169926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169928⟩, True.intro⟩, True.intro⟩, step169929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118668 : Forces 14 118 13 [1,6,10,0,4,9,12,0,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153168
  decide +kernel

theorem step169930 : Forces 14 118 15 [1,6,10,0,4,9,0,12,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169931 : Forces 14 118 15 [1,6,10,14,4,9,0,12,8,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step178738 : Forces 14 118 16 [1,6,10,0,4,9,14,12,8,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178739 : Forces 14 118 16 [1,6,10,15,4,9,14,12,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178740 : Forces 14 118 16 [1,6,10,0,4,9,14,12,8,11,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169932 : Forces 14 118 15 [1,6,10,0,4,9,14,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step178738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169933 : Forces 14 118 15 [1,6,10,0,4,9,0,12,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153169 : Forces 14 118 14 [1,6,10,0,4,9,0,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step169930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169931⟩, True.intro⟩, True.intro⟩, step169932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118669 : Forces 14 118 13 [1,6,10,0,4,9,0,12,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153169
  decide +kernel

theorem step118670 : Forces 14 118 13 [1,6,10,0,4,9,0,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71776 : Forces 14 118 12 [1,6,10,0,4,9,0,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step118666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118667⟩, True.intro⟩, True.intro⟩, step118668⟩, step118669⟩, True.intro⟩, True.intro⟩, step118670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71777 : Forces 14 118 12 [1,6,10,0,4,9,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37984 : Forces 14 118 11 [1,6,10,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71773⟩, True.intro⟩, True.intro⟩, step71774⟩, step71775⟩, True.intro⟩, step71776⟩, step71777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37985 : Forces 14 118 11 [1,6,0,10,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step71778 : Forces 14 118 12 [1,6,0,0,4,9,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step118671 : Forces 14 118 13 [1,6,11,0,4,9,10,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step118672 : Forces 14 118 13 [1,6,11,12,4,9,10,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step118673 : Forces 14 118 13 [1,6,11,0,4,9,10,12,8,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354914a40a51c78c41852082902),(1333,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step169934 : Forces 14 118 15 [1,6,11,0,4,9,10,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169935 : Forces 14 118 15 [1,6,11,14,4,9,10,0,8,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step169936 : Forces 14 118 15 [1,6,11,0,4,9,10,14,8,12,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9ab50d5a478c41852082902),(1333,p 0xd5ac2908)] ?_
  decide +kernel

theorem step169937 : Forces 14 118 15 [1,6,11,0,4,9,10,0,8,12,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step153170 : Forces 14 118 14 [1,6,11,0,4,9,10,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step169934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169936⟩, True.intro⟩, True.intro⟩, step169937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118674 : Forces 14 118 13 [1,6,11,0,4,9,10,0,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153170
  decide +kernel

theorem step118675 : Forces 14 118 13 [1,6,11,0,4,9,10,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71779 : Forces 14 118 12 [1,6,11,0,4,9,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118673⟩, True.intro⟩, step118674⟩, step118675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71780 : Forces 14 118 12 [1,6,0,11,4,9,10,0,8,0,0,3,2] [] Required := by
  refine priced 41 [(2,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step71781 : Forces 14 118 12 [1,6,0,0,4,9,10,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step71782 : Forces 14 118 12 [1,6,0,0,4,9,10,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step118676 : Forces 14 118 13 [1,6,0,0,4,9,10,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step118677 : Forces 14 118 13 [1,6,12,0,4,9,10,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118678 : Forces 14 118 13 [1,6,0,12,4,9,10,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118679 : Forces 14 118 13 [1,6,0,0,4,9,10,12,8,0,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x366a922d4814a38f34518828c2),(1,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step118680 : Forces 14 118 13 [1,6,0,0,4,9,10,0,8,12,11,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step71783 : Forces 14 118 12 [1,6,0,0,4,9,10,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step118676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118677⟩, step118678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118679⟩, True.intro⟩, step118680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37986 : Forces 14 118 11 [1,6,0,0,4,9,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71779⟩, step71780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71781⟩, True.intro⟩, step71782⟩, step71783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71784 : Forces 14 118 12 [1,6,0,0,4,9,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step71785 : Forces 14 118 12 [1,6,11,0,4,9,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step71786 : Forces 14 118 12 [1,6,0,11,4,9,0,10,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71787 : Forces 14 118 12 [1,6,0,0,4,9,11,10,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step71788 : Forces 14 118 12 [1,6,0,0,4,9,0,10,8,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step118681 : Forces 14 118 13 [1,6,0,0,4,9,0,10,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step118682 : Forces 14 118 13 [1,6,12,0,4,9,0,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118683 : Forces 14 118 13 [1,6,0,12,4,9,0,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step178741 : Forces 14 118 16 [1,6,0,0,4,9,12,10,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step178742 : Forces 14 118 16 [1,6,15,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step178743 : Forces 14 118 16 [1,6,0,15,4,9,12,10,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step178744 : Forces 14 118 16 [1,6,0,0,4,9,12,10,8,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step169938 : Forces 14 118 15 [1,6,0,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step178741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178742⟩, step178743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153171 : Forces 14 118 14 [1,6,0,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169938
  decide +kernel

theorem step118684 : Forces 14 118 13 [1,6,0,0,4,9,12,10,8,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step153171
  decide +kernel

theorem step118685 : Forces 14 118 13 [1,6,0,0,4,9,0,10,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step71789 : Forces 14 118 12 [1,6,0,0,4,9,0,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step118681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118682⟩, step118683⟩, True.intro⟩, True.intro⟩, step118684⟩, True.intro⟩, True.intro⟩, step118685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37987 : Forces 14 118 11 [1,6,0,0,4,9,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71785⟩, step71786⟩, True.intro⟩, True.intro⟩, step71787⟩, True.intro⟩, True.intro⟩, step71788⟩, step71789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71790 : Forces 14 118 12 [1,6,0,0,4,9,0,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step71791 : Forces 14 118 12 [1,6,11,0,4,9,0,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step71792 : Forces 14 118 12 [1,6,0,11,4,9,0,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step118686 : Forces 14 118 13 [1,6,0,0,4,9,11,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step118687 : Forces 14 118 13 [1,6,12,0,4,9,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step118688 : Forces 14 118 13 [1,6,0,12,4,9,11,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118689 : Forces 14 118 13 [1,6,0,0,4,9,11,12,8,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118690 : Forces 14 118 13 [1,6,0,0,4,9,11,0,8,10,12,3,2] [] Required := by
  refine priced 13 [(1,p 0x2e520e250610828f34518828c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step71793 : Forces 14 118 12 [1,6,0,0,4,9,11,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step118686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118687⟩, step118688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118689⟩, True.intro⟩, True.intro⟩, step118690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71794 : Forces 14 118 12 [1,6,0,0,4,9,0,11,8,10,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step71795 : Forces 14 118 12 [1,6,0,0,4,9,0,0,8,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step37988 : Forces 14 118 11 [1,6,0,0,4,9,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step71790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71791⟩, step71792⟩, True.intro⟩, True.intro⟩, step71793⟩, step71794⟩, True.intro⟩, True.intro⟩, step71795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37989 : Forces 14 118 11 [1,6,0,0,4,9,0,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20422 : Forces 14 118 10 [1,6,0,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37984⟩, step37985⟩, True.intro⟩, True.intro⟩, step37986⟩, step37987⟩, True.intro⟩, step37988⟩, step37989⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
