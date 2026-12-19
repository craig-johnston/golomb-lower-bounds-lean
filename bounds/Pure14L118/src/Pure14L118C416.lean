import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31756 : Forces 14 118 11 [1,3,0,0,6,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step31757 : Forces 14 118 11 [1,3,10,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step31758 : Forces 14 118 11 [1,3,0,10,6,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0x6db354936a92730939441c834618830c2),(228,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step58602 : Forces 14 118 12 [1,3,0,0,6,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step58603 : Forces 14 118 12 [1,3,11,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58604 : Forces 14 118 12 [1,3,0,11,6,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x36d9aa4972907128309414420834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step100491 : Forces 14 118 13 [1,3,0,0,6,8,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step141113 : Forces 14 118 14 [1,3,12,0,6,8,10,11,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141114 : Forces 14 118 14 [1,3,12,13,6,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step185434 : Forces 14 118 18 [1,3,12,0,6,8,10,11,9,13,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185435 : Forces 14 118 18 [1,3,12,17,6,8,10,11,9,13,0,5,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step185436 : Forces 14 118 18 [1,3,12,0,6,8,10,11,9,13,17,5,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step182108 : Forces 14 118 17 [1,3,12,0,6,8,10,11,9,13,0,5,2] [] Required := by
  refine splitGap ?_ step185434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175931 : Forces 14 118 16 [1,3,12,0,6,8,10,11,9,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182108
  decide +kernel

theorem step165524 : Forces 14 118 15 [1,3,12,0,6,8,10,11,9,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175931
  decide +kernel

theorem step141115 : Forces 14 118 14 [1,3,12,0,6,8,10,11,9,13,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165524
  decide +kernel

theorem step141116 : Forces 14 118 14 [1,3,12,0,6,8,10,11,9,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100492 : Forces 14 118 13 [1,3,12,0,6,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step141113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141115⟩, step141116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100493 : Forces 14 118 13 [1,3,0,12,6,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step100494 : Forces 14 118 13 [1,3,0,0,6,8,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141117 : Forces 14 118 14 [1,3,0,0,6,8,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141118 : Forces 14 118 14 [1,3,13,0,6,8,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141119 : Forces 14 118 14 [1,3,0,13,6,8,10,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141120 : Forces 14 118 14 [1,3,0,0,6,8,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step100495 : Forces 14 118 13 [1,3,0,0,6,8,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step141117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141118⟩, step141119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58605 : Forces 14 118 12 [1,3,0,0,6,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100492⟩, step100493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100494⟩, step100495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100496 : Forces 14 118 13 [1,3,0,0,6,8,10,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step141121 : Forces 14 118 14 [1,3,12,0,6,8,10,0,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141122 : Forces 14 118 14 [1,3,12,13,6,8,10,0,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185437 : Forces 14 118 18 [1,3,12,0,6,8,10,13,9,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185438 : Forces 14 118 18 [1,3,12,17,6,8,10,13,9,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step185439 : Forces 14 118 18 [1,3,12,0,6,8,10,13,9,11,17,5,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step182109 : Forces 14 118 17 [1,3,12,0,6,8,10,13,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step185437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175932 : Forces 14 118 16 [1,3,12,0,6,8,10,13,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182109
  decide +kernel

theorem step165525 : Forces 14 118 15 [1,3,12,0,6,8,10,13,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175932
  decide +kernel

theorem step141123 : Forces 14 118 14 [1,3,12,0,6,8,10,13,9,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165525
  decide +kernel

theorem step141124 : Forces 14 118 14 [1,3,12,0,6,8,10,0,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100497 : Forces 14 118 13 [1,3,12,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step141121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141123⟩, True.intro⟩, True.intro⟩, step141124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100498 : Forces 14 118 13 [1,3,0,12,6,8,10,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141125 : Forces 14 118 14 [1,3,0,0,6,8,10,12,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step175933 : Forces 14 118 16 [1,3,13,0,6,8,10,12,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step175934 : Forces 14 118 16 [1,3,13,15,6,8,10,12,9,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step175935 : Forces 14 118 16 [1,3,13,0,6,8,10,12,9,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165526 : Forces 14 118 15 [1,3,13,0,6,8,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step175933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141126 : Forces 14 118 14 [1,3,13,0,6,8,10,12,9,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165526
  decide +kernel

theorem step141127 : Forces 14 118 14 [1,3,0,13,6,8,10,12,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141128 : Forces 14 118 14 [1,3,0,0,6,8,10,12,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100499 : Forces 14 118 13 [1,3,0,0,6,8,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step141125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141126⟩, step141127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141129 : Forces 14 118 14 [1,3,0,0,6,8,10,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step141130 : Forces 14 118 14 [1,3,13,0,6,8,10,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141131 : Forces 14 118 14 [1,3,0,13,6,8,10,0,9,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141132 : Forces 14 118 14 [1,3,0,0,6,8,10,13,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step100500 : Forces 14 118 13 [1,3,0,0,6,8,10,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step141129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141130⟩, step141131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58606 : Forces 14 118 12 [1,3,0,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step100496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100497⟩, step100498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100499⟩, True.intro⟩, True.intro⟩, step100500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58607 : Forces 14 118 12 [1,3,0,0,6,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31759 : Forces 14 118 11 [1,3,0,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58603⟩, step58604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58605⟩, True.intro⟩, step58606⟩, step58607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58608 : Forces 14 118 12 [1,3,0,0,6,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step58609 : Forces 14 118 12 [1,3,11,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58610 : Forces 14 118 12 [1,3,0,11,6,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step58611 : Forces 14 118 12 [1,3,0,0,6,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step100501 : Forces 14 118 13 [1,3,0,0,6,8,0,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141133 : Forces 14 118 14 [1,3,12,0,6,8,0,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141134 : Forces 14 118 14 [1,3,12,13,6,8,0,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185440 : Forces 14 118 18 [1,3,12,0,6,8,13,10,9,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185441 : Forces 14 118 18 [1,3,12,17,6,8,13,10,9,11,0,5,2] [] Required := by
  refine collision 2 6 6 10 43 ?_
  decide +kernel

theorem step185442 : Forces 14 118 18 [1,3,12,0,6,8,13,10,9,11,17,5,2] [] Required := by
  refine collision 4 8 8 11 37 ?_
  decide +kernel

theorem step182110 : Forces 14 118 17 [1,3,12,0,6,8,13,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step185440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175936 : Forces 14 118 16 [1,3,12,0,6,8,13,10,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182110
  decide +kernel

theorem step165527 : Forces 14 118 15 [1,3,12,0,6,8,13,10,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175936
  decide +kernel

theorem step141135 : Forces 14 118 14 [1,3,12,0,6,8,13,10,9,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165527
  decide +kernel

theorem step141136 : Forces 14 118 14 [1,3,12,0,6,8,0,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100502 : Forces 14 118 13 [1,3,12,0,6,8,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step141133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141134⟩, True.intro⟩, True.intro⟩, step141135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100503 : Forces 14 118 13 [1,3,0,12,6,8,0,10,9,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100504 : Forces 14 118 13 [1,3,0,0,6,8,12,10,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100505 : Forces 14 118 13 [1,3,0,0,6,8,0,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58612 : Forces 14 118 12 [1,3,0,0,6,8,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step100501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100502⟩, step100503⟩, True.intro⟩, True.intro⟩, step100504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100506 : Forces 14 118 13 [1,3,0,0,6,8,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step100507 : Forces 14 118 13 [1,3,12,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100508 : Forces 14 118 13 [1,3,0,12,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step141137 : Forces 14 118 14 [1,3,0,0,6,8,12,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141138 : Forces 14 118 14 [1,3,13,0,6,8,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141139 : Forces 14 118 14 [1,3,0,13,6,8,12,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141140 : Forces 14 118 14 [1,3,0,0,6,8,12,10,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100509 : Forces 14 118 13 [1,3,0,0,6,8,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step141137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141138⟩, step141139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141141 : Forces 14 118 14 [1,3,0,0,6,8,0,10,9,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141142 : Forces 14 118 14 [1,3,13,0,6,8,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141143 : Forces 14 118 14 [1,3,0,13,6,8,0,10,9,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141144 : Forces 14 118 14 [1,3,0,0,6,8,13,10,9,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step100510 : Forces 14 118 13 [1,3,0,0,6,8,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step141141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141142⟩, step141143⟩, True.intro⟩, True.intro⟩, step141144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58613 : Forces 14 118 12 [1,3,0,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step100506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100507⟩, step100508⟩, True.intro⟩, True.intro⟩, step100509⟩, True.intro⟩, True.intro⟩, step100510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31760 : Forces 14 118 11 [1,3,0,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58609⟩, step58610⟩, True.intro⟩, True.intro⟩, step58611⟩, True.intro⟩, True.intro⟩, step58612⟩, step58613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58614 : Forces 14 118 12 [1,3,0,0,6,8,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step58615 : Forces 14 118 12 [1,3,11,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58616 : Forces 14 118 12 [1,3,0,11,6,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step58617 : Forces 14 118 12 [1,3,0,0,6,8,11,0,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step100511 : Forces 14 118 13 [1,3,0,0,6,8,0,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141145 : Forces 14 118 14 [1,3,12,0,6,8,0,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141146 : Forces 14 118 14 [1,3,12,13,6,8,0,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step185443 : Forces 14 118 18 [1,3,12,0,6,8,13,11,9,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185444 : Forces 14 118 18 [1,3,12,17,6,8,13,11,9,10,0,5,2] [] Required := by
  refine collision 2 6 6 10 43 ?_
  decide +kernel

theorem step185445 : Forces 14 118 18 [1,3,12,0,6,8,13,11,9,10,17,5,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step182111 : Forces 14 118 17 [1,3,12,0,6,8,13,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step185443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175937 : Forces 14 118 16 [1,3,12,0,6,8,13,11,9,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182111
  decide +kernel

theorem step165528 : Forces 14 118 15 [1,3,12,0,6,8,13,11,9,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175937
  decide +kernel

theorem step141147 : Forces 14 118 14 [1,3,12,0,6,8,13,11,9,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165528
  decide +kernel

theorem step141148 : Forces 14 118 14 [1,3,12,0,6,8,0,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100512 : Forces 14 118 13 [1,3,12,0,6,8,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step141145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141146⟩, True.intro⟩, True.intro⟩, step141147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100513 : Forces 14 118 13 [1,3,0,12,6,8,0,11,9,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100514 : Forces 14 118 13 [1,3,0,0,6,8,12,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step100515 : Forces 14 118 13 [1,3,0,0,6,8,0,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58618 : Forces 14 118 12 [1,3,0,0,6,8,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step100511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100512⟩, step100513⟩, True.intro⟩, True.intro⟩, step100514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100516 : Forces 14 118 13 [1,3,0,0,6,8,0,0,9,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step100517 : Forces 14 118 13 [1,3,12,0,6,8,0,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100518 : Forces 14 118 13 [1,3,0,12,6,8,0,0,9,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100519 : Forces 14 118 13 [1,3,0,0,6,8,12,0,9,10,11,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step100520 : Forces 14 118 13 [1,3,0,0,6,8,0,12,9,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58619 : Forces 14 118 12 [1,3,0,0,6,8,0,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step100516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100517⟩, step100518⟩, True.intro⟩, True.intro⟩, step100519⟩, step100520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31761 : Forces 14 118 11 [1,3,0,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step58614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58615⟩, step58616⟩, True.intro⟩, True.intro⟩, step58617⟩, step58618⟩, True.intro⟩, True.intro⟩, step58619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58620 : Forces 14 118 12 [1,3,0,0,6,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step58621 : Forces 14 118 12 [1,3,11,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58622 : Forces 14 118 12 [1,3,0,11,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step100521 : Forces 14 118 13 [1,3,0,0,6,8,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step100522 : Forces 14 118 13 [1,3,12,0,6,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141149 : Forces 14 118 14 [1,3,0,12,6,8,11,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step141150 : Forces 14 118 14 [1,3,13,12,6,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182112 : Forces 14 118 17 [1,3,0,12,6,8,11,13,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182113 : Forces 14 118 17 [1,3,16,12,6,8,11,13,9,0,10,5,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step182114 : Forces 14 118 17 [1,3,0,12,6,8,11,13,9,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175938 : Forces 14 118 16 [1,3,0,12,6,8,11,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165529 : Forces 14 118 15 [1,3,0,12,6,8,11,13,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175938
  decide +kernel

theorem step141151 : Forces 14 118 14 [1,3,0,12,6,8,11,13,9,0,10,5,2] [] Required := by
  refine advance 4 6 ?_ step165529
  decide +kernel

theorem step141152 : Forces 14 118 14 [1,3,0,12,6,8,11,0,9,13,10,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step100523 : Forces 14 118 13 [1,3,0,12,6,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141151⟩, True.intro⟩, step141152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141153 : Forces 14 118 14 [1,3,0,0,6,8,11,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141154 : Forces 14 118 14 [1,3,13,0,6,8,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141155 : Forces 14 118 14 [1,3,0,13,6,8,11,12,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141156 : Forces 14 118 14 [1,3,0,0,6,8,11,12,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step100524 : Forces 14 118 13 [1,3,0,0,6,8,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141154⟩, step141155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100525 : Forces 14 118 13 [1,3,0,0,6,8,11,0,9,12,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step58623 : Forces 14 118 12 [1,3,0,0,6,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step100521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100522⟩, step100523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100524⟩, True.intro⟩, step100525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100526 : Forces 14 118 13 [1,3,0,0,6,8,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step100527 : Forces 14 118 13 [1,3,12,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141157 : Forces 14 118 14 [1,3,0,12,6,8,0,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step141158 : Forces 14 118 14 [1,3,13,12,6,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182115 : Forces 14 118 17 [1,3,0,12,6,8,13,11,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182116 : Forces 14 118 17 [1,3,16,12,6,8,13,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182117 : Forces 14 118 17 [1,3,0,12,6,8,13,11,9,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175939 : Forces 14 118 16 [1,3,0,12,6,8,13,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165530 : Forces 14 118 15 [1,3,0,12,6,8,13,11,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175939
  decide +kernel

theorem step141159 : Forces 14 118 14 [1,3,0,12,6,8,13,11,9,0,10,5,2] [] Required := by
  refine advance 4 6 ?_ step165530
  decide +kernel

theorem step141160 : Forces 14 118 14 [1,3,0,12,6,8,0,11,9,13,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0xa92730939441c834618830c2),(257,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step100528 : Forces 14 118 13 [1,3,0,12,6,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141159⟩, True.intro⟩, True.intro⟩, step141160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100529 : Forces 14 118 13 [1,3,0,0,6,8,12,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step141161 : Forces 14 118 14 [1,3,0,0,6,8,0,11,9,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141162 : Forces 14 118 14 [1,3,13,0,6,8,0,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141163 : Forces 14 118 14 [1,3,0,13,6,8,0,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step141164 : Forces 14 118 14 [1,3,0,0,6,8,13,11,9,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step100530 : Forces 14 118 13 [1,3,0,0,6,8,0,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step141161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141162⟩, step141163⟩, True.intro⟩, True.intro⟩, step141164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58624 : Forces 14 118 12 [1,3,0,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step100526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100527⟩, step100528⟩, True.intro⟩, True.intro⟩, step100529⟩, True.intro⟩, True.intro⟩, step100530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100531 : Forces 14 118 13 [1,3,0,0,6,8,0,0,9,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step100532 : Forces 14 118 13 [1,3,12,0,6,8,0,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step100533 : Forces 14 118 13 [1,3,0,12,6,8,0,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step100534 : Forces 14 118 13 [1,3,0,0,6,8,12,0,9,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step100535 : Forces 14 118 13 [1,3,0,0,6,8,0,12,9,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58625 : Forces 14 118 12 [1,3,0,0,6,8,0,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step100531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100532⟩, step100533⟩, True.intro⟩, True.intro⟩, step100534⟩, step100535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31762 : Forces 14 118 11 [1,3,0,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step58620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58621⟩, step58622⟩, True.intro⟩, True.intro⟩, step58623⟩, step58624⟩, True.intro⟩, step58625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17325 : Forces 14 118 10 [1,3,0,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31757⟩, step31758⟩, True.intro⟩, True.intro⟩, step31759⟩, step31760⟩, True.intro⟩, step31761⟩, step31762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31763 : Forces 14 118 11 [1,3,0,0,6,8,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step31764 : Forces 14 118 11 [1,3,10,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step58626 : Forces 14 118 12 [1,3,0,10,6,8,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step58627 : Forces 14 118 12 [1,3,11,10,6,8,0,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58628 : Forces 14 118 12 [1,3,0,10,6,8,11,0,0,9,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46d72907128308414420834618830c2),(1,p 0x1b356a36a928388418420a2c518828c2),(3,p 0x2d6b264210),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step100536 : Forces 14 118 13 [1,3,0,10,6,8,0,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100537 : Forces 14 118 13 [1,3,12,10,6,8,0,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step100538 : Forces 14 118 13 [1,3,0,10,6,8,12,11,0,9,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0xd9ab51b352814938a4984a4a34618830c2),(625,p 0x6cd5a8d96940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step100539 : Forces 14 118 13 [1,3,0,10,6,8,0,11,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step141165 : Forces 14 118 14 [1,3,0,10,6,8,0,11,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step141166 : Forces 14 118 14 [1,3,13,10,6,8,0,11,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141167 : Forces 14 118 14 [1,3,0,10,6,8,13,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step141168 : Forces 14 118 14 [1,3,0,10,6,8,0,11,13,9,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step100540 : Forces 14 118 13 [1,3,0,10,6,8,0,11,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step141165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141167⟩, True.intro⟩, step141168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58629 : Forces 14 118 12 [1,3,0,10,6,8,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100538⟩, True.intro⟩, step100539⟩, True.intro⟩, step100540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58630 : Forces 14 118 12 [1,3,0,10,6,8,0,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step58631 : Forces 14 118 12 [1,3,0,10,6,8,0,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31765 : Forces 14 118 11 [1,3,0,10,6,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58628⟩, step58629⟩, step58630⟩, True.intro⟩, step58631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58632 : Forces 14 118 12 [1,3,0,0,6,8,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step58633 : Forces 14 118 12 [1,3,11,0,6,8,10,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step100541 : Forces 14 118 13 [1,3,0,11,6,8,10,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step100542 : Forces 14 118 13 [1,3,12,11,6,8,10,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step141169 : Forces 14 118 14 [1,3,0,11,6,8,10,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141170 : Forces 14 118 14 [1,3,13,11,6,8,10,12,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step141171 : Forces 14 118 14 [1,3,0,11,6,8,10,12,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step141172 : Forces 14 118 14 [1,3,0,11,6,8,10,12,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100543 : Forces 14 118 13 [1,3,0,11,6,8,10,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141171⟩, True.intro⟩, step141172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141173 : Forces 14 118 14 [1,3,0,11,6,8,10,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step141174 : Forces 14 118 14 [1,3,13,11,6,8,10,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step141175 : Forces 14 118 14 [1,3,0,11,6,8,10,13,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step141176 : Forces 14 118 14 [1,3,0,11,6,8,10,0,12,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100544 : Forces 14 118 13 [1,3,0,11,6,8,10,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141175⟩, True.intro⟩, True.intro⟩, step141176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100545 : Forces 14 118 13 [1,3,0,11,6,8,10,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58634 : Forces 14 118 12 [1,3,0,11,6,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100543⟩, step100544⟩, True.intro⟩, step100545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100546 : Forces 14 118 13 [1,3,0,0,6,8,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141177 : Forces 14 118 14 [1,3,12,0,6,8,10,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141178 : Forces 14 118 14 [1,3,12,13,6,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step141179 : Forces 14 118 14 [1,3,12,0,6,8,10,11,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step141180 : Forces 14 118 14 [1,3,12,0,6,8,10,11,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100547 : Forces 14 118 13 [1,3,12,0,6,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141179⟩, True.intro⟩, step141180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100548 : Forces 14 118 13 [1,3,0,12,6,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step100549 : Forces 14 118 13 [1,3,0,0,6,8,10,11,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step100550 : Forces 14 118 13 [1,3,0,0,6,8,10,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step58635 : Forces 14 118 12 [1,3,0,0,6,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100547⟩, step100548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100549⟩, True.intro⟩, step100550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100551 : Forces 14 118 13 [1,3,0,0,6,8,10,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step141181 : Forces 14 118 14 [1,3,12,0,6,8,10,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141182 : Forces 14 118 14 [1,3,12,13,6,8,10,0,11,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step141183 : Forces 14 118 14 [1,3,12,0,6,8,10,13,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step141184 : Forces 14 118 14 [1,3,12,0,6,8,10,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100552 : Forces 14 118 13 [1,3,12,0,6,8,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step141181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141183⟩, True.intro⟩, True.intro⟩, step141184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100553 : Forces 14 118 13 [1,3,0,12,6,8,10,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141185 : Forces 14 118 14 [1,3,0,0,6,8,10,12,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step175940 : Forces 14 118 16 [1,3,13,0,6,8,10,12,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step175941 : Forces 14 118 16 [1,3,13,15,6,8,10,12,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step175942 : Forces 14 118 16 [1,3,13,0,6,8,10,12,11,9,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165531 : Forces 14 118 15 [1,3,13,0,6,8,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step175940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141186 : Forces 14 118 14 [1,3,13,0,6,8,10,12,11,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165531
  decide +kernel

theorem step141187 : Forces 14 118 14 [1,3,0,13,6,8,10,12,11,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141188 : Forces 14 118 14 [1,3,0,0,6,8,10,12,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100554 : Forces 14 118 13 [1,3,0,0,6,8,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step141185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141186⟩, step141187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100555 : Forces 14 118 13 [1,3,0,0,6,8,10,0,11,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step58636 : Forces 14 118 12 [1,3,0,0,6,8,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step100551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100552⟩, step100553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100554⟩, True.intro⟩, True.intro⟩, step100555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58637 : Forces 14 118 12 [1,3,0,0,6,8,10,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31766 : Forces 14 118 11 [1,3,0,0,6,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58633⟩, step58634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58635⟩, step58636⟩, True.intro⟩, step58637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58638 : Forces 14 118 12 [1,3,0,0,6,8,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step58639 : Forces 14 118 12 [1,3,11,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step100556 : Forces 14 118 13 [1,3,0,11,6,8,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100557 : Forces 14 118 13 [1,3,12,11,6,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step141189 : Forces 14 118 14 [1,3,0,11,6,8,12,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141190 : Forces 14 118 14 [1,3,13,11,6,8,12,10,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step141191 : Forces 14 118 14 [1,3,0,11,6,8,12,10,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step141192 : Forces 14 118 14 [1,3,0,11,6,8,12,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100558 : Forces 14 118 13 [1,3,0,11,6,8,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141191⟩, True.intro⟩, step141192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100559 : Forces 14 118 13 [1,3,0,11,6,8,0,10,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100560 : Forces 14 118 13 [1,3,0,11,6,8,0,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58640 : Forces 14 118 12 [1,3,0,11,6,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100558⟩, True.intro⟩, step100559⟩, True.intro⟩, step100560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100561 : Forces 14 118 13 [1,3,0,0,6,8,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141193 : Forces 14 118 14 [1,3,12,0,6,8,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141194 : Forces 14 118 14 [1,3,12,13,6,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step185446 : Forces 14 118 18 [1,3,12,0,6,8,11,10,13,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185447 : Forces 14 118 18 [1,3,12,17,6,8,11,10,13,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step185448 : Forces 14 118 18 [1,3,12,0,6,8,11,10,13,9,17,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step182118 : Forces 14 118 17 [1,3,12,0,6,8,11,10,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step185446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175943 : Forces 14 118 16 [1,3,12,0,6,8,11,10,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182118
  decide +kernel

theorem step165532 : Forces 14 118 15 [1,3,12,0,6,8,11,10,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step175943
  decide +kernel

theorem step141195 : Forces 14 118 14 [1,3,12,0,6,8,11,10,13,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165532
  decide +kernel

theorem step141196 : Forces 14 118 14 [1,3,12,0,6,8,11,10,0,9,13,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step100562 : Forces 14 118 13 [1,3,12,0,6,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141195⟩, True.intro⟩, step141196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141197 : Forces 14 118 14 [1,3,0,12,6,8,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141198 : Forces 14 118 14 [1,3,13,12,6,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step141199 : Forces 14 118 14 [1,3,0,12,6,8,11,10,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141200 : Forces 14 118 14 [1,3,0,12,6,8,11,10,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step100563 : Forces 14 118 13 [1,3,0,12,6,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141199⟩, True.intro⟩, step141200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100564 : Forces 14 118 13 [1,3,0,0,6,8,11,10,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step100565 : Forces 14 118 13 [1,3,0,0,6,8,11,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58641 : Forces 14 118 12 [1,3,0,0,6,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100562⟩, step100563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100564⟩, True.intro⟩, step100565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100566 : Forces 14 118 13 [1,3,0,0,6,8,0,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141201 : Forces 14 118 14 [1,3,12,0,6,8,0,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141202 : Forces 14 118 14 [1,3,12,13,6,8,0,10,11,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step141203 : Forces 14 118 14 [1,3,12,0,6,8,13,10,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141204 : Forces 14 118 14 [1,3,12,0,6,8,0,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100567 : Forces 14 118 13 [1,3,12,0,6,8,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step141201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141202⟩, True.intro⟩, True.intro⟩, step141203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100568 : Forces 14 118 13 [1,3,0,12,6,8,0,10,11,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100569 : Forces 14 118 13 [1,3,0,0,6,8,12,10,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100570 : Forces 14 118 13 [1,3,0,0,6,8,0,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58642 : Forces 14 118 12 [1,3,0,0,6,8,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step100566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100567⟩, step100568⟩, True.intro⟩, True.intro⟩, step100569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100571 : Forces 14 118 13 [1,3,0,0,6,8,0,10,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step100572 : Forces 14 118 13 [1,3,12,0,6,8,0,10,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100573 : Forces 14 118 13 [1,3,0,12,6,8,0,10,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100574 : Forces 14 118 13 [1,3,0,0,6,8,12,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step141205 : Forces 14 118 14 [1,3,0,0,6,8,0,10,12,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141206 : Forces 14 118 14 [1,3,13,0,6,8,0,10,12,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141207 : Forces 14 118 14 [1,3,0,13,6,8,0,10,12,9,11,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step141208 : Forces 14 118 14 [1,3,0,0,6,8,13,10,12,9,11,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step100575 : Forces 14 118 13 [1,3,0,0,6,8,0,10,12,9,11,5,2] [] Required := by
  refine splitGap ?_ step141205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141206⟩, step141207⟩, True.intro⟩, True.intro⟩, step141208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58643 : Forces 14 118 12 [1,3,0,0,6,8,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step100571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100572⟩, step100573⟩, True.intro⟩, True.intro⟩, step100574⟩, True.intro⟩, step100575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31767 : Forces 14 118 11 [1,3,0,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58639⟩, step58640⟩, True.intro⟩, True.intro⟩, step58641⟩, True.intro⟩, step58642⟩, True.intro⟩, step58643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58644 : Forces 14 118 12 [1,3,0,0,6,8,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step58645 : Forces 14 118 12 [1,3,11,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step58646 : Forces 14 118 12 [1,3,0,11,6,8,0,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step58647 : Forces 14 118 12 [1,3,0,0,6,8,11,0,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step100576 : Forces 14 118 13 [1,3,0,0,6,8,0,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141209 : Forces 14 118 14 [1,3,12,0,6,8,0,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141210 : Forces 14 118 14 [1,3,12,13,6,8,0,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141211 : Forces 14 118 14 [1,3,12,0,6,8,13,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141212 : Forces 14 118 14 [1,3,12,0,6,8,0,11,10,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step100577 : Forces 14 118 13 [1,3,12,0,6,8,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141210⟩, True.intro⟩, True.intro⟩, step141211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100578 : Forces 14 118 13 [1,3,0,12,6,8,0,11,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step141213 : Forces 14 118 14 [1,3,0,0,6,8,12,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step175944 : Forces 14 118 16 [1,3,13,0,6,8,12,11,10,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step175945 : Forces 14 118 16 [1,3,13,15,6,8,12,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step175946 : Forces 14 118 16 [1,3,13,0,6,8,12,11,10,9,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step165533 : Forces 14 118 15 [1,3,13,0,6,8,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step175944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141214 : Forces 14 118 14 [1,3,13,0,6,8,12,11,10,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165533
  decide +kernel

theorem step141215 : Forces 14 118 14 [1,3,0,13,6,8,12,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141216 : Forces 14 118 14 [1,3,0,0,6,8,12,11,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100579 : Forces 14 118 13 [1,3,0,0,6,8,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141214⟩, step141215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100580 : Forces 14 118 13 [1,3,0,0,6,8,0,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58648 : Forces 14 118 12 [1,3,0,0,6,8,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step100576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100577⟩, step100578⟩, True.intro⟩, True.intro⟩, step100579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100581 : Forces 14 118 13 [1,3,0,0,6,8,0,0,10,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step100582 : Forces 14 118 13 [1,3,12,0,6,8,0,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100583 : Forces 14 118 13 [1,3,0,12,6,8,0,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100584 : Forces 14 118 13 [1,3,0,0,6,8,12,0,10,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step100585 : Forces 14 118 13 [1,3,0,0,6,8,0,12,10,9,11,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1524e612728f34618830c2),(953,p 0x111ce60e728d1c318818c2),(476,p 0x78e730b1c318818c2)] ?_
  decide +kernel

theorem step58649 : Forces 14 118 12 [1,3,0,0,6,8,0,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step100581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100582⟩, step100583⟩, True.intro⟩, True.intro⟩, step100584⟩, step100585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31768 : Forces 14 118 11 [1,3,0,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step58644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58645⟩, step58646⟩, True.intro⟩, True.intro⟩, step58647⟩, step58648⟩, True.intro⟩, True.intro⟩, step58649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31769 : Forces 14 118 11 [1,3,0,0,6,8,0,0,0,9,10,5,2] [] Required := by
  refine priced 10002 [(667,p 0x1b5d320e610728d2c518828c2),(1333,p 0x154d11ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step17326 : Forces 14 118 10 [1,3,0,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31764⟩, step31765⟩, True.intro⟩, True.intro⟩, step31766⟩, step31767⟩, step31768⟩, True.intro⟩, step31769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17327 : Forces 14 118 10 [1,3,0,0,6,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step17328 : Forces 14 118 10 [1,3,0,0,6,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
