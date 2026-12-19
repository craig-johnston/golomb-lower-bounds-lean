import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40448 : Forces 14 118 11 [1,6,0,0,0,0,9,8,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step40449 : Forces 14 118 11 [1,6,10,0,0,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step77723 : Forces 14 118 12 [1,6,0,10,0,0,9,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77724 : Forces 14 118 12 [1,6,11,10,0,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step77725 : Forces 14 118 12 [1,6,0,10,11,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step157259 : Forces 14 118 14 [1,6,0,10,0,11,9,8,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step157260 : Forces 14 118 14 [1,6,13,10,0,11,9,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157261 : Forces 14 118 14 [1,6,0,10,13,11,9,8,4,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c34518828c2),(1111,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step157262 : Forces 14 118 14 [1,6,0,10,0,11,9,8,4,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step172138 : Forces 14 118 15 [1,6,0,10,0,11,9,8,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172139 : Forces 14 118 15 [1,6,14,10,0,11,9,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step172140 : Forces 14 118 15 [1,6,0,10,14,11,9,8,4,0,13,3,2] [] Required := by
  refine priced 40 [(2,p 0x1b35491aa40b51c528c34518828c2),(5,p 0x2a529224318818c2)] ?_
  decide +kernel

theorem step172141 : Forces 14 118 15 [1,6,0,10,0,11,9,8,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157263 : Forces 14 118 14 [1,6,0,10,0,11,9,8,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172139⟩, True.intro⟩, step172140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125763 : Forces 14 118 13 [1,6,0,10,0,11,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157260⟩, True.intro⟩, step157261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157262⟩, step157263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77726 : Forces 14 118 12 [1,6,0,10,0,11,9,8,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step125763
  decide +kernel

theorem step77727 : Forces 14 118 12 [1,6,0,10,0,0,9,8,4,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab48b5a0aa239482c518828c2),(1,p 0xd5ac79a294824418820c2)] ?_
  decide +kernel

theorem step77728 : Forces 14 118 12 [1,6,0,10,0,0,9,8,4,0,11,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40a51c9a239482c518828c2),(1,p 0x1b354918a40a51c99e31482c418820c2),(9,p 0x34529418c6)] ?_
  decide +kernel

theorem step40450 : Forces 14 118 11 [1,6,0,10,0,0,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77724⟩, True.intro⟩, step77725⟩, step77726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77727⟩, step77728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40451 : Forces 14 118 11 [1,6,0,0,10,0,9,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35491aa40a51c992628f34518828c2),(357,p 0x6db354916a40a51c992628f34518828c2),(715,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40452 : Forces 14 118 11 [1,6,0,0,0,10,9,8,4,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x6db35491aa40a51c528c4cf34518828c2),(285,p 0x6db354918a40a51c528c4cf2c518828c2),(1143,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40453 : Forces 14 118 11 [1,6,0,0,0,0,9,8,4,10,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a1ab4954cf2c518828c2),(312,p 0x1b356a1ab49344f2c518828c2),(625,p 0x1b356a16b4933cb2c418820c2)] ?_
  decide +kernel

theorem step40454 : Forces 14 118 11 [1,6,0,0,0,0,9,8,4,0,10,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366a92354814a3933cd2c518828c2),(278,p 0x366a922d4814a3933cb2c418820c2),(555,p 0xa94a48f34b24318818c2),(556,p 0xa94a48f34b1c318818c2),(555,p 0xa94a48d2c91c318818c2),(2500,p 0x6962108)] ?_
  decide +kernel

theorem step21648 : Forces 14 118 10 [1,6,0,0,0,0,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40449⟩, step40450⟩, step40451⟩, step40452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40453⟩, step40454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21649 : Forces 14 118 10 [1,6,0,0,0,0,0,8,4,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21650 : Forces 14 118 10 [1,6,0,0,0,0,0,8,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step11602 : Forces 14 118 9 [1,6,0,0,0,0,0,0,4,8,0,3,2] [] Required := by
  refine priced 9999 [(145,p 0x1b356a1ab4995554cf34518828c2),(580,p 0x1b356a1ab49755344f34518828c2),(289,p 0x1b356a1ab4955533cd2c418820c2),(145,p 0xf34529418c6)] ?_
  decide +kernel

theorem step11603 : Forces 14 118 9 [1,6,0,0,0,0,0,0,4,0,8,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9aa4954d33cd2c418820c2),(2,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step4893 : Forces 14 118 8 [1,0,6,0,0,0,0,0,4,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f1883162882),(2,p 0x36d94a4954d13cd1083122082),(2,p 0x3652944d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21651 : Forces 14 118 10 [1,7,6,0,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a278c41852082902),(2,p 0x1b6ca524aa689e68841842082102),(2,p 0x6ca5289a279a2108)] ?_
  decide +kernel

theorem step21652 : Forces 14 118 10 [1,7,6,9,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a925d54cf1ca40c51852882942),(1,p 0xdb66a925554cf18a40a51852882942),(2,p 0x1b54a5249a679a2948)] ?_
  decide +kernel

theorem step40455 : Forces 14 118 11 [1,7,6,0,9,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step40456 : Forces 14 118 11 [1,7,6,10,9,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step77729 : Forces 14 118 12 [1,7,6,0,9,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77730 : Forces 14 118 12 [1,7,6,11,9,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step125764 : Forces 14 118 13 [1,7,6,0,9,10,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125765 : Forces 14 118 13 [1,7,6,12,9,10,11,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180058 : Forces 14 118 16 [1,7,6,0,9,10,11,12,4,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step180059 : Forces 14 118 16 [1,7,6,15,9,10,11,12,4,0,0,3,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step180060 : Forces 14 118 16 [1,7,6,0,9,10,11,12,4,15,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180061 : Forces 14 118 16 [1,7,6,0,9,10,11,12,4,0,15,3,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48a52068c41852082902),(769,p 0x152949122106),(770,p 0x54a5242108)] ?_
  decide +kernel

theorem step172142 : Forces 14 118 15 [1,7,6,0,9,10,11,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step180058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180060⟩, step180061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157264 : Forces 14 118 14 [1,7,6,0,9,10,11,12,4,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172142
  decide +kernel

theorem step125766 : Forces 14 118 13 [1,7,6,0,9,10,11,12,4,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157264
  decide +kernel

theorem step180062 : Forces 14 118 16 [1,7,6,0,9,10,11,0,4,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180063 : Forces 14 118 16 [1,7,6,15,9,10,11,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180064 : Forces 14 118 16 [1,7,6,0,9,10,11,15,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step180065 : Forces 14 118 16 [1,7,6,0,9,10,11,0,4,12,15,3,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step172143 : Forces 14 118 15 [1,7,6,0,9,10,11,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step180062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180064⟩, True.intro⟩, True.intro⟩, step180065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157265 : Forces 14 118 14 [1,7,6,0,9,10,11,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172143
  decide +kernel

theorem step125767 : Forces 14 118 13 [1,7,6,0,9,10,11,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157265
  decide +kernel

theorem step125768 : Forces 14 118 13 [1,7,6,0,9,10,11,0,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step77731 : Forces 14 118 12 [1,7,6,0,9,10,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125766⟩, True.intro⟩, step125767⟩, step125768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125769 : Forces 14 118 13 [1,7,6,0,9,10,0,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125770 : Forces 14 118 13 [1,7,6,12,9,10,0,11,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step184483 : Forces 14 118 17 [1,7,6,0,9,10,12,11,4,0,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step184484 : Forces 14 118 17 [1,7,6,16,9,10,12,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step184485 : Forces 14 118 17 [1,7,6,0,9,10,12,11,4,16,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184486 : Forces 14 118 17 [1,7,6,0,9,10,12,11,4,0,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step180066 : Forces 14 118 16 [1,7,6,0,9,10,12,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step184483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184485⟩, step184486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172144 : Forces 14 118 15 [1,7,6,0,9,10,12,11,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step180066
  decide +kernel

theorem step157266 : Forces 14 118 14 [1,7,6,0,9,10,12,11,4,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172144
  decide +kernel

theorem step125771 : Forces 14 118 13 [1,7,6,0,9,10,12,11,4,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157266
  decide +kernel

theorem step125772 : Forces 14 118 13 [1,7,6,0,9,10,0,11,4,12,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step125773 : Forces 14 118 13 [1,7,6,0,9,10,0,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77732 : Forces 14 118 12 [1,7,6,0,9,10,0,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125770⟩, True.intro⟩, True.intro⟩, step125771⟩, True.intro⟩, True.intro⟩, step125772⟩, step125773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77733 : Forces 14 118 12 [1,7,6,0,9,10,0,0,4,11,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692aa92730739468c41852082902),(477,p 0x1ab5933c73982108),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step77734 : Forces 14 118 12 [1,7,6,0,9,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40457 : Forces 14 118 11 [1,7,6,0,9,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77730⟩, True.intro⟩, True.intro⟩, step77731⟩, step77732⟩, True.intro⟩, step77733⟩, step77734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77735 : Forces 14 118 12 [1,7,6,0,9,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77736 : Forces 14 118 12 [1,7,6,11,9,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step125774 : Forces 14 118 13 [1,7,6,0,9,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125775 : Forces 14 118 13 [1,7,6,12,9,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180067 : Forces 14 118 16 [1,7,6,0,9,11,10,12,4,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step180068 : Forces 14 118 16 [1,7,6,15,9,11,10,12,4,0,0,3,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step186253 : Forces 14 118 18 [1,7,6,0,9,11,10,12,4,15,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186254 : Forces 14 118 18 [1,7,6,17,9,11,10,12,4,15,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step186255 : Forces 14 118 18 [1,7,6,0,9,11,10,12,4,15,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step184487 : Forces 14 118 17 [1,7,6,0,9,11,10,12,4,15,0,3,2] [] Required := by
  refine splitGap ?_ step186253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180069 : Forces 14 118 16 [1,7,6,0,9,11,10,12,4,15,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184487
  decide +kernel

theorem step180070 : Forces 14 118 16 [1,7,6,0,9,11,10,12,4,0,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172145 : Forces 14 118 15 [1,7,6,0,9,11,10,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step180067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180069⟩, step180070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157267 : Forces 14 118 14 [1,7,6,0,9,11,10,12,4,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172145
  decide +kernel

theorem step125776 : Forces 14 118 13 [1,7,6,0,9,11,10,12,4,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157267
  decide +kernel

theorem step180071 : Forces 14 118 16 [1,7,6,0,9,11,10,0,4,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180072 : Forces 14 118 16 [1,7,6,15,9,11,10,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186256 : Forces 14 118 18 [1,7,6,0,9,11,10,15,4,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186257 : Forces 14 118 18 [1,7,6,17,9,11,10,15,4,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step186258 : Forces 14 118 18 [1,7,6,0,9,11,10,15,4,12,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184488 : Forces 14 118 17 [1,7,6,0,9,11,10,15,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180073 : Forces 14 118 16 [1,7,6,0,9,11,10,15,4,12,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184488
  decide +kernel

theorem step180074 : Forces 14 118 16 [1,7,6,0,9,11,10,0,4,12,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172146 : Forces 14 118 15 [1,7,6,0,9,11,10,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step180071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180073⟩, True.intro⟩, True.intro⟩, step180074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157268 : Forces 14 118 14 [1,7,6,0,9,11,10,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172146
  decide +kernel

theorem step125777 : Forces 14 118 13 [1,7,6,0,9,11,10,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157268
  decide +kernel

theorem step125778 : Forces 14 118 13 [1,7,6,0,9,11,10,0,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step77737 : Forces 14 118 12 [1,7,6,0,9,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125776⟩, True.intro⟩, step125777⟩, step125778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125779 : Forces 14 118 13 [1,7,6,0,9,0,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125780 : Forces 14 118 13 [1,7,6,12,9,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step125781 : Forces 14 118 13 [1,7,6,0,9,12,10,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125782 : Forces 14 118 13 [1,7,6,0,9,0,10,11,4,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step125783 : Forces 14 118 13 [1,7,6,0,9,0,10,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77738 : Forces 14 118 12 [1,7,6,0,9,0,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125780⟩, True.intro⟩, step125781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125782⟩, step125783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77739 : Forces 14 118 12 [1,7,6,0,9,0,10,0,4,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step77740 : Forces 14 118 12 [1,7,6,0,9,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40458 : Forces 14 118 11 [1,7,6,0,9,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77736⟩, True.intro⟩, step77737⟩, True.intro⟩, step77738⟩, True.intro⟩, step77739⟩, step77740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40459 : Forces 14 118 11 [1,7,6,0,9,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step40460 : Forces 14 118 11 [1,7,6,0,9,0,0,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40461 : Forces 14 118 11 [1,7,6,0,9,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21653 : Forces 14 118 10 [1,7,6,0,9,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40456⟩, True.intro⟩, step40457⟩, step40458⟩, step40459⟩, True.intro⟩, step40460⟩, step40461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40462 : Forces 14 118 11 [1,7,6,0,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step40463 : Forces 14 118 11 [1,7,6,10,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6db35492aa92730f18a40c51852882942),(333,p 0xdaa52925531ce61a2948),(1000,p 0xdaa52924d11ce61a2948),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step77741 : Forces 14 118 12 [1,7,6,0,10,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77742 : Forces 14 118 12 [1,7,6,11,10,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step125784 : Forces 14 118 13 [1,7,6,0,10,9,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125785 : Forces 14 118 13 [1,7,6,12,10,9,11,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step125786 : Forces 14 118 13 [1,7,6,0,10,9,11,12,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb66a92314814a38a51878e41862083102),(3,p 0x6d52949122106),(1,p 0x5294)] ?_
  decide +kernel

theorem step180075 : Forces 14 118 16 [1,7,6,0,10,9,11,0,4,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180076 : Forces 14 118 16 [1,7,6,15,10,9,11,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step180077 : Forces 14 118 16 [1,7,6,0,10,9,11,15,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step180078 : Forces 14 118 16 [1,7,6,0,10,9,11,0,4,12,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step172147 : Forces 14 118 15 [1,7,6,0,10,9,11,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step180075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180077⟩, True.intro⟩, True.intro⟩, step180078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157269 : Forces 14 118 14 [1,7,6,0,10,9,11,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172147
  decide +kernel

theorem step125787 : Forces 14 118 13 [1,7,6,0,10,9,11,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157269
  decide +kernel

theorem step125788 : Forces 14 118 13 [1,7,6,0,10,9,11,0,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step77743 : Forces 14 118 12 [1,7,6,0,10,9,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125786⟩, True.intro⟩, step125787⟩, step125788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125789 : Forces 14 118 13 [1,7,6,0,10,9,0,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125790 : Forces 14 118 13 [1,7,6,12,10,9,0,11,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step125791 : Forces 14 118 13 [1,7,6,0,10,9,12,11,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb66a92314814a38a51878e41862083102),(3,p 0x6d52949122106),(1,p 0x5294)] ?_
  decide +kernel

theorem step125792 : Forces 14 118 13 [1,7,6,0,10,9,0,11,4,12,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step125793 : Forces 14 118 13 [1,7,6,0,10,9,0,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77744 : Forces 14 118 12 [1,7,6,0,10,9,0,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125790⟩, True.intro⟩, True.intro⟩, step125791⟩, True.intro⟩, True.intro⟩, step125792⟩, step125793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77745 : Forces 14 118 12 [1,7,6,0,10,9,0,0,4,11,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692aa92730739468c41852082902),(477,p 0x1ab5933c73982108),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step77746 : Forces 14 118 12 [1,7,6,0,10,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40464 : Forces 14 118 11 [1,7,6,0,10,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77742⟩, True.intro⟩, True.intro⟩, step77743⟩, step77744⟩, True.intro⟩, step77745⟩, step77746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77747 : Forces 14 118 12 [1,7,6,0,0,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step77748 : Forces 14 118 12 [1,7,6,11,0,9,10,0,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step125794 : Forces 14 118 13 [1,7,6,0,11,9,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125795 : Forces 14 118 13 [1,7,6,12,11,9,10,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step125796 : Forces 14 118 13 [1,7,6,0,11,9,10,12,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb66a92314814a38a51878e41862083102),(3,p 0x6d52949122106),(1,p 0x5294)] ?_
  decide +kernel

theorem step180079 : Forces 14 118 16 [1,7,6,0,11,9,10,0,4,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180080 : Forces 14 118 16 [1,7,6,15,11,9,10,0,4,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step180081 : Forces 14 118 16 [1,7,6,0,11,9,10,15,4,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180082 : Forces 14 118 16 [1,7,6,0,11,9,10,0,4,12,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172148 : Forces 14 118 15 [1,7,6,0,11,9,10,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step180079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180081⟩, True.intro⟩, True.intro⟩, step180082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157270 : Forces 14 118 14 [1,7,6,0,11,9,10,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172148
  decide +kernel

theorem step125797 : Forces 14 118 13 [1,7,6,0,11,9,10,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157270
  decide +kernel

theorem step125798 : Forces 14 118 13 [1,7,6,0,11,9,10,0,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step77749 : Forces 14 118 12 [1,7,6,0,11,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125796⟩, True.intro⟩, step125797⟩, step125798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77750 : Forces 14 118 12 [1,7,6,0,0,9,10,11,4,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xdaa529229481e58841842082102),(2666,p 0x1b54a5246922106),(1334,p 0x152949162108)] ?_
  decide +kernel

theorem step125799 : Forces 14 118 13 [1,7,6,0,0,9,10,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step125800 : Forces 14 118 13 [1,7,6,12,0,9,10,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x1b356a1ab495290712830f18a40c51852882942),(185,p 0x6cd5a86ad254a41c4a0c3c62902946),(556,p 0x9420294a)] ?_
  decide +kernel

theorem step184489 : Forces 14 118 17 [1,7,6,0,12,9,10,0,4,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step184490 : Forces 14 118 17 [1,7,6,16,12,9,10,0,4,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step184491 : Forces 14 118 17 [1,7,6,0,12,9,10,16,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184492 : Forces 14 118 17 [1,7,6,0,12,9,10,0,4,11,16,3,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step180083 : Forces 14 118 16 [1,7,6,0,12,9,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step184489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184491⟩, True.intro⟩, True.intro⟩, step184492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172149 : Forces 14 118 15 [1,7,6,0,12,9,10,0,4,11,0,3,2] [] Required := by
  refine advance 8 10 ?_ step180083
  decide +kernel

theorem step157271 : Forces 14 118 14 [1,7,6,0,12,9,10,0,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172149
  decide +kernel

theorem step125801 : Forces 14 118 13 [1,7,6,0,12,9,10,0,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157271
  decide +kernel

theorem step125802 : Forces 14 118 13 [1,7,6,0,0,9,10,12,4,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435691e68a41842082102),(3,p 0x294a)] ?_
  decide +kernel

theorem step125803 : Forces 14 118 13 [1,7,6,0,0,9,10,0,4,11,12,3,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step77751 : Forces 14 118 12 [1,7,6,0,0,9,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125800⟩, step125801⟩, True.intro⟩, True.intro⟩, step125802⟩, True.intro⟩, True.intro⟩, step125803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77752 : Forces 14 118 12 [1,7,6,0,0,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40465 : Forces 14 118 11 [1,7,6,0,0,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77748⟩, step77749⟩, True.intro⟩, True.intro⟩, step77750⟩, True.intro⟩, step77751⟩, step77752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40466 : Forces 14 118 11 [1,7,6,0,0,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step40467 : Forces 14 118 11 [1,7,6,0,0,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40468 : Forces 14 118 11 [1,7,6,0,0,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21654 : Forces 14 118 10 [1,7,6,0,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40463⟩, step40464⟩, True.intro⟩, step40465⟩, step40466⟩, True.intro⟩, step40467⟩, step40468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40469 : Forces 14 118 11 [1,7,6,0,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step40470 : Forces 14 118 11 [1,7,6,10,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77753 : Forces 14 118 12 [1,7,6,0,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77754 : Forces 14 118 12 [1,7,6,11,10,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step125804 : Forces 14 118 13 [1,7,6,0,10,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125805 : Forces 14 118 13 [1,7,6,12,10,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step125806 : Forces 14 118 13 [1,7,6,0,10,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step180084 : Forces 14 118 16 [1,7,6,0,10,11,9,0,4,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180085 : Forces 14 118 16 [1,7,6,15,10,11,9,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186259 : Forces 14 118 18 [1,7,6,0,10,11,9,15,4,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186260 : Forces 14 118 18 [1,7,6,17,10,11,9,15,4,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step186261 : Forces 14 118 18 [1,7,6,0,10,11,9,15,4,12,17,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step184493 : Forces 14 118 17 [1,7,6,0,10,11,9,15,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180086 : Forces 14 118 16 [1,7,6,0,10,11,9,15,4,12,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184493
  decide +kernel

theorem step180087 : Forces 14 118 16 [1,7,6,0,10,11,9,0,4,12,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step172150 : Forces 14 118 15 [1,7,6,0,10,11,9,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step180084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180086⟩, True.intro⟩, True.intro⟩, step180087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157272 : Forces 14 118 14 [1,7,6,0,10,11,9,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172150
  decide +kernel

theorem step125807 : Forces 14 118 13 [1,7,6,0,10,11,9,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157272
  decide +kernel

theorem step125808 : Forces 14 118 13 [1,7,6,0,10,11,9,0,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step77755 : Forces 14 118 12 [1,7,6,0,10,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125806⟩, True.intro⟩, step125807⟩, step125808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77756 : Forces 14 118 12 [1,7,6,0,10,0,9,11,4,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x36a94a48f18c5162106),(1,p 0x2ea94a4863182108)] ?_
  decide +kernel

theorem step77757 : Forces 14 118 12 [1,7,6,0,10,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step77758 : Forces 14 118 12 [1,7,6,0,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40471 : Forces 14 118 11 [1,7,6,0,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77754⟩, True.intro⟩, step77755⟩, True.intro⟩, step77756⟩, True.intro⟩, step77757⟩, step77758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77759 : Forces 14 118 12 [1,7,6,0,0,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step77760 : Forces 14 118 12 [1,7,6,11,0,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa495290712830f1ca40c51852882942),(417,p 0x36a94a49325071a2948),(417,p 0xdaa52924c941c294a)] ?_
  decide +kernel

theorem step125809 : Forces 14 118 13 [1,7,6,0,11,10,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125810 : Forces 14 118 13 [1,7,6,12,11,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step125811 : Forces 14 118 13 [1,7,6,0,11,10,9,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step180088 : Forces 14 118 16 [1,7,6,0,11,10,9,0,4,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180089 : Forces 14 118 16 [1,7,6,15,11,10,9,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step180090 : Forces 14 118 16 [1,7,6,0,11,10,9,15,4,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180091 : Forces 14 118 16 [1,7,6,0,11,10,9,0,4,12,15,3,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step172151 : Forces 14 118 15 [1,7,6,0,11,10,9,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step180088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180090⟩, True.intro⟩, True.intro⟩, step180091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157273 : Forces 14 118 14 [1,7,6,0,11,10,9,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172151
  decide +kernel

theorem step125812 : Forces 14 118 13 [1,7,6,0,11,10,9,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157273
  decide +kernel

theorem step125813 : Forces 14 118 13 [1,7,6,0,11,10,9,0,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step77761 : Forces 14 118 12 [1,7,6,0,11,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125811⟩, True.intro⟩, step125812⟩, step125813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77762 : Forces 14 118 12 [1,7,6,0,0,10,9,11,4,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xdaa529229481e58841842082102),(2666,p 0x1b54a5246922106),(1334,p 0x152949162108)] ?_
  decide +kernel

theorem step77763 : Forces 14 118 12 [1,7,6,0,0,10,9,0,4,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e68a41852082902),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step77764 : Forces 14 118 12 [1,7,6,0,0,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40472 : Forces 14 118 11 [1,7,6,0,0,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77760⟩, step77761⟩, True.intro⟩, True.intro⟩, step77762⟩, True.intro⟩, step77763⟩, step77764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40473 : Forces 14 118 11 [1,7,6,0,0,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step40474 : Forces 14 118 11 [1,7,6,0,0,0,9,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40475 : Forces 14 118 11 [1,7,6,0,0,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21655 : Forces 14 118 10 [1,7,6,0,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40470⟩, step40471⟩, step40472⟩, True.intro⟩, step40473⟩, True.intro⟩, step40474⟩, step40475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21656 : Forces 14 118 10 [1,7,6,0,0,0,0,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step21657 : Forces 14 118 10 [1,7,6,0,0,0,0,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step21658 : Forces 14 118 10 [1,7,6,0,0,0,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step11604 : Forces 14 118 9 [1,7,6,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21652⟩, step21653⟩, step21654⟩, step21655⟩, step21656⟩, True.intro⟩, step21657⟩, step21658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4894 : Forces 14 118 8 [1,7,6,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11604
  decide +kernel

theorem step4895 : Forces 14 118 8 [1,0,6,7,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x1b6cd524baa9a2394818a3162882),(66,p 0x1b6cd524aa699e394818a3162882),(131,p 0x1b6cd524aa699e314814a3122082),(66,p 0x1b6cc524aa699e314814a3122082),(263,p 0x1b54a5249a679a314814a3122082),(264,p 0x36a94a4934cf14a5122082),(65,p 0x36a94a4933cd14a5122082)] ?_
  decide +kernel

end Pure14L118
