import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24747 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24748 : Forces 14 118 11 [1,6,10,0,4,0,0,8,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step24749 : Forces 14 118 11 [1,6,0,10,4,0,0,8,0,0,9,2,3] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step24750 : Forces 14 118 11 [1,6,0,0,4,10,0,8,0,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step84469 : Forces 14 118 13 [1,6,0,0,4,0,10,8,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84470 : Forces 14 118 13 [1,6,12,0,4,0,10,8,0,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84471 : Forces 14 118 13 [1,6,0,12,4,0,10,8,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step84472 : Forces 14 118 13 [1,6,0,0,4,12,10,8,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x36992940b1c318818c2),(833,p 0x2a992940b1c318818c2),(2500,p 0x1525291618c6)] ?_
  decide +kernel

theorem step84473 : Forces 14 118 13 [1,6,0,0,4,0,10,8,12,0,9,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa40a51c992628f34518828c2),(1000,p 0xa52868c628b1c318818c2),(333,p 0x14a50d18c51618c6)] ?_
  decide +kernel

theorem step84474 : Forces 14 118 13 [1,6,0,0,4,0,10,8,0,12,9,2,3] [] Required := by
  refine priced 10002 [(370,p 0xd96940a49c890628f2c518828c2),(371,p 0xd94940949c890628d2c518828c2),(1111,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step45892 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step84469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84470⟩, step84471⟩, True.intro⟩, step84472⟩, True.intro⟩, True.intro⟩, step84473⟩, step84474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24751 : Forces 14 118 11 [1,6,0,0,4,0,10,8,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step45892
  decide +kernel

theorem step24752 : Forces 14 118 11 [1,6,0,0,4,0,0,8,10,0,9,2,3] [] Required := by
  refine priced 5002 [(345,p 0x366a9235482a992628f34518828c2),(517,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step24753 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,10,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13158 : Forces 14 118 10 [1,6,0,0,4,0,0,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step24747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24748⟩, step24749⟩, True.intro⟩, step24750⟩, step24751⟩, True.intro⟩, step24752⟩, step24753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13159 : Forces 14 118 10 [1,6,0,0,4,0,0,0,8,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step24754 : Forces 14 118 11 [1,6,9,0,4,0,0,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step24755 : Forces 14 118 11 [1,6,9,10,4,0,0,0,8,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step45893 : Forces 14 118 12 [1,6,9,0,4,10,0,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step45894 : Forces 14 118 12 [1,6,9,11,4,10,0,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step84475 : Forces 14 118 13 [1,6,9,0,4,10,11,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step84476 : Forces 14 118 13 [1,6,9,12,4,10,11,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step84477 : Forces 14 118 13 [1,6,9,0,4,10,11,12,8,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x6db354914a40a51c78c41862083102),(1905,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step131805 : Forces 14 118 14 [1,6,9,0,4,10,11,0,8,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131806 : Forces 14 118 14 [1,6,9,13,4,10,11,0,8,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step131807 : Forces 14 118 14 [1,6,9,0,4,10,11,13,8,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step131808 : Forces 14 118 14 [1,6,9,0,4,10,11,0,8,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84478 : Forces 14 118 13 [1,6,9,0,4,10,11,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step131805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131807⟩, True.intro⟩, True.intro⟩, step131808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84479 : Forces 14 118 13 [1,6,9,0,4,10,11,0,8,0,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45895 : Forces 14 118 12 [1,6,9,0,4,10,11,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step84475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84477⟩, True.intro⟩, step84478⟩, step84479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45896 : Forces 14 118 12 [1,6,9,0,4,10,0,11,8,0,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48c520a92730939478c41862083102),(357,p 0x1b54a52488e73073942908),(536,p 0x64a52839ce),(179,p 0xa52839ce)] ?_
  decide +kernel

theorem step84480 : Forces 14 118 13 [1,6,9,0,4,10,0,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step84481 : Forces 14 118 13 [1,6,9,12,4,10,0,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step131809 : Forces 14 118 14 [1,6,9,0,4,10,12,0,8,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131810 : Forces 14 118 14 [1,6,9,13,4,10,12,0,8,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step131811 : Forces 14 118 14 [1,6,9,0,4,10,12,13,8,11,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48c5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step131812 : Forces 14 118 14 [1,6,9,0,4,10,12,0,8,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84482 : Forces 14 118 13 [1,6,9,0,4,10,12,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step131809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131811⟩, True.intro⟩, True.intro⟩, step131812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84483 : Forces 14 118 13 [1,6,9,0,4,10,0,12,8,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step84484 : Forces 14 118 13 [1,6,9,0,4,10,0,0,8,11,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45897 : Forces 14 118 12 [1,6,9,0,4,10,0,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step84480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84481⟩, True.intro⟩, True.intro⟩, step84482⟩, step84483⟩, True.intro⟩, True.intro⟩, step84484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45898 : Forces 14 118 12 [1,6,9,0,4,10,0,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24756 : Forces 14 118 11 [1,6,9,0,4,10,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45894⟩, True.intro⟩, True.intro⟩, step45895⟩, step45896⟩, True.intro⟩, step45897⟩, step45898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45899 : Forces 14 118 12 [1,6,9,0,4,0,10,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45900 : Forces 14 118 12 [1,6,9,11,4,0,10,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45901 : Forces 14 118 12 [1,6,9,0,4,11,10,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84485 : Forces 14 118 13 [1,6,9,0,4,0,10,11,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84486 : Forces 14 118 13 [1,6,9,12,4,0,10,11,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step84487 : Forces 14 118 13 [1,6,9,0,4,12,10,11,8,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131813 : Forces 14 118 14 [1,6,9,0,4,0,10,11,8,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131814 : Forces 14 118 14 [1,6,9,13,4,0,10,11,8,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step160151 : Forces 14 118 15 [1,6,9,0,4,13,10,11,8,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160152 : Forces 14 118 15 [1,6,9,14,4,13,10,11,8,12,0,2,3] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step160153 : Forces 14 118 15 [1,6,9,0,4,13,10,11,8,12,14,2,3] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step131815 : Forces 14 118 14 [1,6,9,0,4,13,10,11,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step160151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131816 : Forces 14 118 14 [1,6,9,0,4,0,10,11,8,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84488 : Forces 14 118 13 [1,6,9,0,4,0,10,11,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step131813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131814⟩, True.intro⟩, step131815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84489 : Forces 14 118 13 [1,6,9,0,4,0,10,11,8,0,12,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48a520528e44831468a41852082902),(769,p 0x52943463142908),(1539,p 0x52943463142108)] ?_
  decide +kernel

theorem step45902 : Forces 14 118 12 [1,6,9,0,4,0,10,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step84485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84486⟩, True.intro⟩, step84487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84488⟩, step84489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84490 : Forces 14 118 13 [1,6,9,0,4,0,10,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84491 : Forces 14 118 13 [1,6,9,12,4,0,10,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84492 : Forces 14 118 13 [1,6,9,0,4,12,10,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131817 : Forces 14 118 14 [1,6,9,0,4,0,10,12,8,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131818 : Forces 14 118 14 [1,6,9,13,4,0,10,12,8,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step160154 : Forces 14 118 15 [1,6,9,0,4,13,10,12,8,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160155 : Forces 14 118 15 [1,6,9,14,4,13,10,12,8,11,0,2,3] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step160156 : Forces 14 118 15 [1,6,9,0,4,13,10,12,8,11,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step131819 : Forces 14 118 14 [1,6,9,0,4,13,10,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step160154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131820 : Forces 14 118 14 [1,6,9,0,4,0,10,12,8,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84493 : Forces 14 118 13 [1,6,9,0,4,0,10,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step131817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131818⟩, True.intro⟩, step131819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84494 : Forces 14 118 13 [1,6,9,0,4,0,10,0,8,11,12,2,3] [] Required := by
  refine priced 10000 [(714,p 0x2a4a0e44831468a41852082902),(715,p 0x990838f1cc5162106),(714,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step45903 : Forces 14 118 12 [1,6,9,0,4,0,10,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step84490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84491⟩, True.intro⟩, step84492⟩, True.intro⟩, step84493⟩, True.intro⟩, True.intro⟩, step84494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45904 : Forces 14 118 12 [1,6,9,0,4,0,10,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24757 : Forces 14 118 11 [1,6,9,0,4,0,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45900⟩, True.intro⟩, step45901⟩, True.intro⟩, step45902⟩, True.intro⟩, step45903⟩, step45904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45905 : Forces 14 118 12 [1,6,9,0,4,0,0,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step45906 : Forces 14 118 12 [1,6,9,11,4,0,0,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45907 : Forces 14 118 12 [1,6,9,0,4,11,0,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84495 : Forces 14 118 13 [1,6,9,0,4,0,11,10,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84496 : Forces 14 118 13 [1,6,9,12,4,0,11,10,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step84497 : Forces 14 118 13 [1,6,9,0,4,12,11,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step84498 : Forces 14 118 13 [1,6,9,0,4,0,11,10,8,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84499 : Forces 14 118 13 [1,6,9,0,4,0,11,10,8,0,12,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520528e4c931478c41852082902),(1333,p 0x52943463142908)] ?_
  decide +kernel

theorem step45908 : Forces 14 118 12 [1,6,9,0,4,0,11,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step84495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84496⟩, True.intro⟩, step84497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84498⟩, step84499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45909 : Forces 14 118 12 [1,6,9,0,4,0,0,10,8,11,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step45910 : Forces 14 118 12 [1,6,9,0,4,0,0,10,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24758 : Forces 14 118 11 [1,6,9,0,4,0,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45906⟩, True.intro⟩, step45907⟩, step45908⟩, True.intro⟩, True.intro⟩, step45909⟩, step45910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45911 : Forces 14 118 12 [1,6,9,0,4,0,0,0,8,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step45912 : Forces 14 118 12 [1,6,9,11,4,0,0,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45913 : Forces 14 118 12 [1,6,9,0,4,11,0,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84500 : Forces 14 118 13 [1,6,9,0,4,0,11,0,8,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84501 : Forces 14 118 13 [1,6,9,12,4,0,11,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84502 : Forces 14 118 13 [1,6,9,0,4,12,11,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step84503 : Forces 14 118 13 [1,6,9,0,4,0,11,12,8,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84504 : Forces 14 118 13 [1,6,9,0,4,0,11,0,8,10,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step45914 : Forces 14 118 12 [1,6,9,0,4,0,11,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step84500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84501⟩, True.intro⟩, step84502⟩, True.intro⟩, step84503⟩, True.intro⟩, True.intro⟩, step84504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45915 : Forces 14 118 12 [1,6,9,0,4,0,0,11,8,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step45916 : Forces 14 118 12 [1,6,9,0,4,0,0,0,8,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24759 : Forces 14 118 11 [1,6,9,0,4,0,0,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step45911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45912⟩, True.intro⟩, step45913⟩, step45914⟩, step45915⟩, True.intro⟩, True.intro⟩, step45916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24760 : Forces 14 118 11 [1,6,9,0,4,0,0,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13160 : Forces 14 118 10 [1,6,9,0,4,0,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24755⟩, True.intro⟩, step24756⟩, step24757⟩, step24758⟩, True.intro⟩, step24759⟩, step24760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13161 : Forces 14 118 10 [1,6,0,9,4,0,0,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(154,p 0xdb66a925d54c9314398834518828c2),(615,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c8314398834518828c2),(154,p 0x1b294a2699e318a24318818c2),(154,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step24761 : Forces 14 118 11 [1,6,0,0,4,9,0,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step24762 : Forces 14 118 11 [1,6,10,0,4,9,0,0,8,0,0,2,3] [] Required := by
  refine priced 9998 [(385,p 0x6db354932a92730939478c41862083102),(384,p 0x6db35492aa92730939478c41852082902),(769,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step24763 : Forces 14 118 11 [1,6,0,10,4,9,0,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step24764 : Forces 14 118 11 [1,6,0,0,4,9,10,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db35492a520e250612828f34518828c2),(257,p 0x1b6ca524990838b1c318818c2),(512,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step24765 : Forces 14 118 11 [1,6,0,0,4,9,0,10,8,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step24766 : Forces 14 118 11 [1,6,0,0,4,9,0,0,8,10,0,2,3] [] Required := by
  refine priced 10004 [(103,p 0x6cd5a86ad26d528e612728f34618830c2),(516,p 0x6cd5a86ad265524e612728f34618830c2),(103,p 0x6cd5a86ad25d524e612728f34518828c2),(412,p 0x3662d44d11ce60e728b1c318818c2),(309,p 0x739c18c6)] ?_
  decide +kernel

theorem step24767 : Forces 14 118 11 [1,6,0,0,4,9,0,0,8,0,10,2,3] [] Required := by
  refine priced 10001 [(370,p 0x366a926d524e612728f34618830c2),(371,p 0x366a9255324e612728f34518828c2),(370,p 0x3252924d11ce60e728b1c318818c2),(370,p 0x14a5111ce71218c6),(371,p 0x44739c18c6)] ?_
  decide +kernel

theorem step13162 : Forces 14 118 10 [1,6,0,0,4,9,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24762⟩, step24763⟩, True.intro⟩, True.intro⟩, step24764⟩, step24765⟩, True.intro⟩, step24766⟩, step24767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24768 : Forces 14 118 11 [1,6,0,0,4,0,9,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step45917 : Forces 14 118 12 [1,6,10,0,4,0,9,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step45918 : Forces 14 118 12 [1,6,10,11,4,0,9,0,8,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step45919 : Forces 14 118 12 [1,6,10,0,4,11,9,0,8,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step84505 : Forces 14 118 13 [1,6,10,0,4,0,9,11,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84506 : Forces 14 118 13 [1,6,10,12,4,0,9,11,8,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step84507 : Forces 14 118 13 [1,6,10,0,4,12,9,11,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step84508 : Forces 14 118 13 [1,6,10,0,4,0,9,11,8,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84509 : Forces 14 118 13 [1,6,10,0,4,0,9,11,8,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45920 : Forces 14 118 12 [1,6,10,0,4,0,9,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step84505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84506⟩, True.intro⟩, step84507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84508⟩, step84509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84510 : Forces 14 118 13 [1,6,10,0,4,0,9,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84511 : Forces 14 118 13 [1,6,10,12,4,0,9,0,8,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84512 : Forces 14 118 13 [1,6,10,0,4,12,9,0,8,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step84513 : Forces 14 118 13 [1,6,10,0,4,0,9,12,8,11,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84514 : Forces 14 118 13 [1,6,10,0,4,0,9,0,8,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45921 : Forces 14 118 12 [1,6,10,0,4,0,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step84510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84511⟩, True.intro⟩, step84512⟩, True.intro⟩, step84513⟩, True.intro⟩, True.intro⟩, step84514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45922 : Forces 14 118 12 [1,6,10,0,4,0,9,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24769 : Forces 14 118 11 [1,6,10,0,4,0,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45918⟩, True.intro⟩, step45919⟩, True.intro⟩, step45920⟩, True.intro⟩, step45921⟩, step45922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24770 : Forces 14 118 11 [1,6,0,10,4,0,9,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step24771 : Forces 14 118 11 [1,6,0,0,4,10,9,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db35492a520e250612828f34518828c2),(257,p 0x1b6ca524990838b1c318818c2),(512,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step45923 : Forces 14 118 12 [1,6,0,0,4,0,9,10,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step45924 : Forces 14 118 12 [1,6,11,0,4,0,9,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step45925 : Forces 14 118 12 [1,6,0,11,4,0,9,10,8,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0x36d9aa48c520528e4c9314418834518828c2),(322,p 0x36d9aa48a520528e4c831439882c518828c2),(323,p 0x1b6cc524529044831439882c518828c2),(322,p 0x1b294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step45926 : Forces 14 118 12 [1,6,0,0,4,11,9,10,8,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step45927 : Forces 14 118 12 [1,6,0,0,4,0,9,10,8,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step45928 : Forces 14 118 12 [1,6,0,0,4,0,9,10,8,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b354918a40a51c992628f34518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24772 : Forces 14 118 11 [1,6,0,0,4,0,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45924⟩, step45925⟩, True.intro⟩, step45926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45927⟩, step45928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24773 : Forces 14 118 11 [1,6,0,0,4,0,9,0,8,10,0,2,3] [] Required := by
  refine priced 10000 [(465,p 0x6cd5a86ad25ca41c992628f34518828c2),(233,p 0x6cd5a86ad254a41c990628f2c518828c2),(232,p 0x6cd5a86ad254a41c990628d2c518828c2),(233,p 0x3662d44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45929 : Forces 14 118 12 [1,6,0,0,4,0,9,0,8,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step45930 : Forces 14 118 12 [1,6,11,0,4,0,9,0,8,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e44831468a41852082902),(1539,p 0x15294926420e3c63142908)] ?_
  decide +kernel

theorem step45931 : Forces 14 118 12 [1,6,0,11,4,0,9,0,8,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45932 : Forces 14 118 12 [1,6,0,0,4,11,9,0,8,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step131821 : Forces 14 118 14 [1,6,0,0,4,0,9,11,8,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131822 : Forces 14 118 14 [1,6,13,0,4,0,9,11,8,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step160157 : Forces 14 118 15 [1,6,0,13,4,0,9,11,8,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160158 : Forces 14 118 15 [1,6,14,13,4,0,9,11,8,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step160159 : Forces 14 118 15 [1,6,0,13,4,14,9,11,8,0,10,2,3] [] Required := by
  refine priced 5002 [(435,p 0xd9aa48b520528e34518828c2),(217,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160160 : Forces 14 118 15 [1,6,0,13,4,0,9,11,8,14,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step131823 : Forces 14 118 14 [1,6,0,13,4,0,9,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step160157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160158⟩, True.intro⟩, True.intro⟩, step160159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131824 : Forces 14 118 14 [1,6,0,0,4,13,9,11,8,0,10,2,3] [] Required := by
  refine priced 13 [(1,p 0x366a92314814a38f34518828c2),(1,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step131825 : Forces 14 118 14 [1,6,0,0,4,0,9,11,8,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step84515 : Forces 14 118 13 [1,6,0,0,4,0,9,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step131821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131822⟩, step131823⟩, True.intro⟩, step131824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45933 : Forces 14 118 12 [1,6,0,0,4,0,9,11,8,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84515
  decide +kernel

theorem step45934 : Forces 14 118 12 [1,6,0,0,4,0,9,0,8,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24774 : Forces 14 118 11 [1,6,0,0,4,0,9,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step45929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45930⟩, step45931⟩, True.intro⟩, step45932⟩, True.intro⟩, step45933⟩, True.intro⟩, step45934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13163 : Forces 14 118 10 [1,6,0,0,4,0,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24769⟩, step24770⟩, True.intro⟩, step24771⟩, True.intro⟩, step24772⟩, True.intro⟩, step24773⟩, step24774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24775 : Forces 14 118 11 [1,6,0,0,4,0,0,9,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step24776 : Forces 14 118 11 [1,6,10,0,4,0,0,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step24777 : Forces 14 118 11 [1,6,0,10,4,0,0,9,8,0,0,2,3] [] Required := by
  refine priced 9997 [(208,p 0x6db35491aa4154c9314418834618830c2),(625,p 0x6db354916a4154c8314398834518828c2),(417,p 0x6ca52889a318a1c318818c2)] ?_
  decide +kernel

theorem step24778 : Forces 14 118 11 [1,6,0,0,4,10,0,9,8,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step45935 : Forces 14 118 12 [1,6,0,0,4,0,10,9,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step45936 : Forces 14 118 12 [1,6,11,0,4,0,10,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step45937 : Forces 14 118 12 [1,6,0,11,4,0,10,9,8,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0x36d9aa48c520528e4c9314418834518828c2),(322,p 0x36d9aa48a520528e4c831439882c518828c2),(323,p 0x1b6cc524529044831439882c518828c2),(322,p 0x1b294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step45938 : Forces 14 118 12 [1,6,0,0,4,11,10,9,8,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step45939 : Forces 14 118 12 [1,6,0,0,4,0,10,9,8,11,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step45940 : Forces 14 118 12 [1,6,0,0,4,0,10,9,8,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b354918a40a51c992628f34518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24779 : Forces 14 118 11 [1,6,0,0,4,0,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step45935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45936⟩, step45937⟩, True.intro⟩, step45938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45939⟩, step45940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24780 : Forces 14 118 11 [1,6,0,0,4,0,0,9,8,10,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step24781 : Forces 14 118 11 [1,6,0,0,4,0,0,9,8,0,10,2,3] [] Required := by
  refine priced 5002 [(345,p 0x366a9235482a992628f34518828c2),(517,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13164 : Forces 14 118 10 [1,6,0,0,4,0,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step24775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24776⟩, step24777⟩, True.intro⟩, step24778⟩, step24779⟩, True.intro⟩, True.intro⟩, step24780⟩, step24781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13165 : Forces 14 118 10 [1,6,0,0,4,0,0,0,8,9,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step24782 : Forces 14 118 11 [1,6,0,0,4,0,0,0,8,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step24783 : Forces 14 118 11 [1,6,10,0,4,0,0,0,8,0,9,2,3] [] Required := by
  refine priced 11 [(1,p 0x366a9255344831468a41852082902),(2,p 0x14a5113c63182108),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step24784 : Forces 14 118 11 [1,6,0,10,4,0,0,0,8,0,9,2,3] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step24785 : Forces 14 118 11 [1,6,0,0,4,10,0,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step84516 : Forces 14 118 13 [1,6,0,0,4,0,10,0,8,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step84517 : Forces 14 118 13 [1,6,12,0,4,0,10,0,8,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831468a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step84518 : Forces 14 118 13 [1,6,0,12,4,0,10,0,8,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step84519 : Forces 14 118 13 [1,6,0,0,4,12,10,0,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step131826 : Forces 14 118 14 [1,6,0,0,4,0,10,12,8,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131827 : Forces 14 118 14 [1,6,13,0,4,0,10,12,8,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step131828 : Forces 14 118 14 [1,6,0,13,4,0,10,12,8,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step173435 : Forces 14 118 16 [1,6,0,0,4,13,10,12,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173436 : Forces 14 118 16 [1,6,15,0,4,13,10,12,8,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step180549 : Forces 14 118 17 [1,6,0,15,4,13,10,12,8,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180550 : Forces 14 118 17 [1,6,16,15,4,13,10,12,8,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step180551 : Forces 14 118 17 [1,6,0,15,4,13,10,12,8,16,9,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step173437 : Forces 14 118 16 [1,6,0,15,4,13,10,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step180549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173438 : Forces 14 118 16 [1,6,0,0,4,13,10,12,8,15,9,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step160161 : Forces 14 118 15 [1,6,0,0,4,13,10,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173436⟩, step173437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131829 : Forces 14 118 14 [1,6,0,0,4,13,10,12,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160161
  decide +kernel

theorem step131830 : Forces 14 118 14 [1,6,0,0,4,0,10,12,8,13,9,2,3] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step84520 : Forces 14 118 13 [1,6,0,0,4,0,10,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step131826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131827⟩, step131828⟩, True.intro⟩, step131829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84521 : Forces 14 118 13 [1,6,0,0,4,0,10,0,8,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step45941 : Forces 14 118 12 [1,6,0,0,4,0,10,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step84516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84517⟩, step84518⟩, True.intro⟩, step84519⟩, True.intro⟩, step84520⟩, True.intro⟩, step84521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24786 : Forces 14 118 11 [1,6,0,0,4,0,10,0,8,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step45941
  decide +kernel

theorem step24787 : Forces 14 118 11 [1,6,0,0,4,0,0,10,8,0,9,2,3] [] Required := by
  refine priced 5002 [(345,p 0x366a9235482a992628f34518828c2),(517,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step24788 : Forces 14 118 11 [1,6,0,0,4,0,0,0,8,10,9,2,3] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step13166 : Forces 14 118 10 [1,6,0,0,4,0,0,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step24782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24783⟩, step24784⟩, True.intro⟩, step24785⟩, step24786⟩, step24787⟩, True.intro⟩, step24788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6232 : Forces 14 118 9 [1,6,0,0,4,0,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step13159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13160⟩, step13161⟩, True.intro⟩, step13162⟩, step13163⟩, step13164⟩, True.intro⟩, step13165⟩, step13166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13167 : Forces 14 118 10 [1,6,0,0,4,0,0,0,0,8,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
