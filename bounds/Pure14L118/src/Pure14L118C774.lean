import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10803 : Forces 14 118 9 [1,0,0,4,0,7,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37747 : Forces 14 118 11 [1,8,0,4,0,7,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step37748 : Forces 14 118 11 [1,8,10,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(1000,p 0x1b6d529282641cc3c62902946),(333,p 0xdb6a94941120e61a3148),(667,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step37749 : Forces 14 118 11 [1,8,0,4,10,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step37750 : Forces 14 118 11 [1,8,0,4,0,7,10,6,0,0,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x6db6cd4a0524e292626414834518828c2),(4,p 0x6db54a4a04a4e25262239482c418820c2),(6,p 0x6db54a4a04a4e25261e314824418820c2),(1,p 0x36daa525025271e314824418820c2)] ?_
  decide +kernel

theorem step71135 : Forces 14 118 12 [1,8,0,4,0,7,0,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71136 : Forces 14 118 12 [1,8,11,4,0,7,0,6,10,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71137 : Forces 14 118 12 [1,8,0,4,11,7,0,6,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71138 : Forces 14 118 12 [1,8,0,4,0,7,11,6,10,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x36d9aa48d520528e29462649483c618830c2),(263,p 0xdb6529229481e31482c418820c2),(790,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step71139 : Forces 14 118 12 [1,8,0,4,0,7,0,6,10,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step71140 : Forces 14 118 12 [1,8,0,4,0,7,0,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37751 : Forces 14 118 11 [1,8,0,4,0,7,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71136⟩, True.intro⟩, step71137⟩, True.intro⟩, step71138⟩, True.intro⟩, True.intro⟩, step71139⟩, step71140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37752 : Forces 14 118 11 [1,8,0,4,0,7,0,6,0,10,0,3,2] [] Required := by
  refine priced 9999 [(92,p 0x6cd5a8d9a941728e62649483c618830c2),(275,p 0x6cd5a8d9a941524e622414834618830c2),(917,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step71141 : Forces 14 118 12 [1,8,0,4,0,7,0,6,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step71142 : Forces 14 118 12 [1,8,11,4,0,7,0,6,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71143 : Forces 14 118 12 [1,8,0,4,11,7,0,6,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117856 : Forces 14 118 13 [1,8,0,4,0,7,11,6,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117857 : Forces 14 118 13 [1,8,12,4,0,7,11,6,0,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step117858 : Forces 14 118 13 [1,8,0,4,12,7,11,6,0,0,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step117859 : Forces 14 118 13 [1,8,0,4,0,7,11,6,12,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step117860 : Forces 14 118 13 [1,8,0,4,0,7,11,6,0,12,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd4a0524e292622414834518828c2),(588,p 0x2a525025271e394824418820c2),(589,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step71144 : Forces 14 118 12 [1,8,0,4,0,7,11,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117857⟩, True.intro⟩, step117858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117859⟩, step117860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117861 : Forces 14 118 13 [1,8,0,4,0,7,0,6,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117862 : Forces 14 118 13 [1,8,12,4,0,7,0,6,11,0,10,3,2] [] Required := by
  refine priced 40 [(1,p 0x365a9229482641cc3c62902946),(3,p 0x36529229482641cc3c62902946),(1,p 0x1b294914a41120e61a3148),(3,p 0xb94a49120e61a3148)] ?_
  decide +kernel

theorem step117863 : Forces 14 118 13 [1,8,0,4,12,7,0,6,11,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step169591 : Forces 14 118 15 [1,8,0,4,0,7,12,6,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169592 : Forces 14 118 15 [1,8,14,4,0,7,12,6,11,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169593 : Forces 14 118 15 [1,8,0,4,14,7,12,6,11,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step169594 : Forces 14 118 15 [1,8,0,4,0,7,12,6,11,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152573 : Forces 14 118 14 [1,8,0,4,0,7,12,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169592⟩, True.intro⟩, step169593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117864 : Forces 14 118 13 [1,8,0,4,0,7,12,6,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152573
  decide +kernel

theorem step117865 : Forces 14 118 13 [1,8,0,4,0,7,0,6,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71145 : Forces 14 118 12 [1,8,0,4,0,7,0,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117862⟩, True.intro⟩, step117863⟩, True.intro⟩, step117864⟩, True.intro⟩, True.intro⟩, step117865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71146 : Forces 14 118 12 [1,8,0,4,0,7,0,6,0,11,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37753 : Forces 14 118 11 [1,8,0,4,0,7,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step71141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71142⟩, True.intro⟩, step71143⟩, True.intro⟩, step71144⟩, True.intro⟩, step71145⟩, step71146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20338 : Forces 14 118 10 [1,8,0,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37748⟩, True.intro⟩, step37749⟩, True.intro⟩, step37750⟩, True.intro⟩, step37751⟩, step37752⟩, step37753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10804 : Forces 14 118 9 [1,8,0,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20338
  decide +kernel

theorem step10805 : Forces 14 118 9 [1,0,8,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10004 [(323,p 0xdb6d96941524e622394818a3162882),(483,p 0xdb6a94941320e61e314818a3122082),(162,p 0x6db54a4a0990730f18a4122082),(484,p 0x6d954a4a0990730d18a4122082),(161,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step10806 : Forces 14 118 9 [1,0,0,4,8,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step10807 : Forces 14 118 9 [1,0,0,4,0,7,8,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step20339 : Forces 14 118 10 [1,0,0,4,0,7,0,6,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step71147 : Forces 14 118 12 [1,9,0,4,0,7,0,6,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71148 : Forces 14 118 12 [1,9,11,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71149 : Forces 14 118 12 [1,9,0,4,11,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71150 : Forces 14 118 12 [1,9,0,4,0,7,11,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x36d9aa48d520528e29462649483c618830c2),(263,p 0xdb6529229481e31482c418820c2),(790,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step71151 : Forces 14 118 12 [1,9,0,4,0,7,0,6,8,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step71152 : Forces 14 118 12 [1,9,0,4,0,7,0,6,8,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step37754 : Forces 14 118 11 [1,9,0,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71148⟩, True.intro⟩, step71149⟩, True.intro⟩, step71150⟩, True.intro⟩, True.intro⟩, step71151⟩, step71152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20340 : Forces 14 118 10 [1,9,0,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37754
  decide +kernel

theorem step20341 : Forces 14 118 10 [1,0,9,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x6db354916a41524e622394818a3162882),(476,p 0x6db294914a41320e61a314814a3122082),(477,p 0x36c94a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step20342 : Forces 14 118 10 [1,0,0,4,9,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a41524e61072873906962882),(217,p 0x36529444739838e1882)] ?_
  decide +kernel

theorem step20343 : Forces 14 118 10 [1,0,0,4,0,7,9,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20344 : Forces 14 118 10 [1,0,0,4,0,7,0,6,8,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x6cd5a86ad231682a49cc4482906962882),(416,p 0x366ad431692649cc3c72905922082),(417,p 0x1b316a2641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step20345 : Forces 14 118 10 [1,0,0,4,0,7,0,6,8,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step10808 : Forces 14 118 9 [1,0,0,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20340⟩, step20341⟩, True.intro⟩, step20342⟩, True.intro⟩, step20343⟩, True.intro⟩, True.intro⟩, step20344⟩, step20345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10809 : Forces 14 118 9 [1,0,0,4,0,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a49cc4472906962882),(1,p 0xd9ab51529282641cc3c62904922082)] ?_
  decide +kernel

theorem step20346 : Forces 14 118 10 [1,0,0,4,0,7,0,6,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step117866 : Forces 14 118 13 [1,9,0,4,0,7,0,6,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step117867 : Forces 14 118 13 [1,9,12,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine priced 20 [(3,p 0x6d529282241cc3462902946),(1,p 0x5d325282241cc3462902946),(6,p 0x4a52)] ?_
  decide +kernel

theorem step117868 : Forces 14 118 13 [1,9,0,4,12,7,0,6,0,0,8,3,2] [] Required := by
  refine priced 10000 [(625,p 0x1b6cd4a0a92730939441c834618830c2),(312,p 0x6d325282241cc24318818c2),(313,p 0x5d325282241cc24318818c2)] ?_
  decide +kernel

theorem step117869 : Forces 14 118 13 [1,9,0,4,0,7,12,6,0,0,8,3,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6cd4a0524e252622414834518828c2),(1072,p 0xdaa4a5025271e314824418820c2),(357,p 0x94a4294a),(714,p 0x4a52)] ?_
  decide +kernel

theorem step169595 : Forces 14 118 15 [1,9,0,4,0,7,0,6,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step169596 : Forces 14 118 15 [1,9,14,4,0,7,0,6,12,0,8,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step169597 : Forces 14 118 15 [1,9,0,4,14,7,0,6,12,0,8,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step178592 : Forces 14 118 16 [1,9,0,4,0,7,14,6,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178593 : Forces 14 118 16 [1,9,15,4,0,7,14,6,12,0,8,3,2] [] Required := by
  refine priced 10005 [(455,p 0x1b35491aa41120a40c51852882942),(909,p 0x1b29491a3148),(909,p 0x294a)] ?_
  decide +kernel

theorem step183817 : Forces 14 118 17 [1,9,0,4,15,7,14,6,12,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183818 : Forces 14 118 17 [1,9,16,4,15,7,14,6,12,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step183819 : Forces 14 118 17 [1,9,0,4,15,7,14,6,12,16,8,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step178594 : Forces 14 118 16 [1,9,0,4,15,7,14,6,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step183817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178595 : Forces 14 118 16 [1,9,0,4,0,7,14,6,12,15,8,3,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step169598 : Forces 14 118 15 [1,9,0,4,0,7,14,6,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step178592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178593⟩, True.intro⟩, step178594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169599 : Forces 14 118 15 [1,9,0,4,0,7,0,6,12,14,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step152574 : Forces 14 118 14 [1,9,0,4,0,7,0,6,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step169595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169596⟩, True.intro⟩, step169597⟩, True.intro⟩, step169598⟩, True.intro⟩, True.intro⟩, step169599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117870 : Forces 14 118 13 [1,9,0,4,0,7,0,6,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step152574
  decide +kernel

theorem step117871 : Forces 14 118 13 [1,9,0,4,0,7,0,6,0,12,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0xd98941524e622414834518828c2),(416,p 0xc94941324e61e39482c418820c2),(417,p 0xa92941320e61a31482c418820c2)] ?_
  decide +kernel

theorem step71153 : Forces 14 118 12 [1,9,0,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step117866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117867⟩, True.intro⟩, step117868⟩, True.intro⟩, step117869⟩, True.intro⟩, step117870⟩, step117871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37755 : Forces 14 118 11 [1,9,0,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step71153
  decide +kernel

theorem step20347 : Forces 14 118 10 [1,9,0,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step37755
  decide +kernel

theorem step20348 : Forces 14 118 10 [1,0,9,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine collision 2 4 10 13 13 ?_
  decide +kernel

theorem step20349 : Forces 14 118 10 [1,0,0,4,9,7,0,6,0,0,8,3,2] [] Required := by
  refine collision 3 5 10 13 13 ?_
  decide +kernel

theorem step20350 : Forces 14 118 10 [1,0,0,4,0,7,9,6,0,0,8,3,2] [] Required := by
  refine priced 10003 [(536,p 0x36c94940949c4a4c4472905922082),(893,p 0x1b54a4a04a4e3c62904922082),(357,p 0xaa64a5034529048a1082),(178,p 0x992940529438a1082),(179,p 0x25290a1082)] ?_
  decide +kernel

theorem step20351 : Forces 14 118 10 [1,0,0,4,0,7,0,6,9,0,8,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step20352 : Forces 14 118 10 [1,0,0,4,0,7,0,6,0,9,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step10810 : Forces 14 118 9 [1,0,0,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step20346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20347⟩, step20348⟩, True.intro⟩, step20349⟩, True.intro⟩, step20350⟩, True.intro⟩, step20351⟩, step20352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4622 : Forces 14 118 8 [1,0,0,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10804⟩, step10805⟩, True.intro⟩, step10806⟩, True.intro⟩, step10807⟩, True.intro⟩, step10808⟩, step10809⟩, step10810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10811 : Forces 14 118 9 [1,0,0,4,0,0,7,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d281493934472906962882),(2,p 0x1b6d529281293913c62904922082),(2,p 0x36aa64a503c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37756 : Forces 14 118 11 [1,8,0,4,0,0,7,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37757 : Forces 14 118 11 [1,8,10,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db5494a04a4e44f18a40a51852882942),(1667,p 0xdaaa92940949c8962948)] ?_
  decide +kernel

theorem step37758 : Forces 14 118 11 [1,8,0,4,10,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6db6cb4a0524e4c8314418834518828c2),(193,p 0x6db54a4a04a4e44731431882c518828c2),(192,p 0xdaa992940631820c6),(192,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step37759 : Forces 14 118 11 [1,8,0,4,0,10,7,6,0,0,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x6db6cd4a0524e292626414834518828c2),(4,p 0x6db54a4a04a4e25262239482c418820c2),(6,p 0x6db54a4a04a4e25261e314824418820c2),(1,p 0x36daa525025271e314824418820c2)] ?_
  decide +kernel

theorem step71154 : Forces 14 118 12 [1,8,0,4,0,0,7,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71155 : Forces 14 118 12 [1,8,11,4,0,0,7,6,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step71156 : Forces 14 118 12 [1,8,0,4,11,0,7,6,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48a520528e4c831441882c518828c2),(1,p 0x36d98a48a520528e4c831439882c518828c2),(1,p 0xd94a50631820c6)] ?_
  decide +kernel

theorem step71157 : Forces 14 118 12 [1,8,0,4,0,11,7,6,10,0,0,3,2] [] Required := by
  refine priced 10003 [(167,p 0x36d9aa48d5206a8e29462649483c618830c2),(500,p 0xdb6529229481e39482c418820c2),(666,p 0xdb6529229481e314824418820c2),(167,p 0x3652942c529020c6)] ?_
  decide +kernel

theorem step71158 : Forces 14 118 12 [1,8,0,4,0,0,7,6,10,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1b356a1ab48d5a0aa2414834518828c2),(1,p 0x1b356a1ab48b5a0aa2414834518828c2),(2,p 0x6cd5a889a31482c418820c2)] ?_
  decide +kernel

theorem step71159 : Forces 14 118 12 [1,8,0,4,0,0,7,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37760 : Forces 14 118 11 [1,8,0,4,0,0,7,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71155⟩, True.intro⟩, step71156⟩, step71157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71158⟩, step71159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37761 : Forces 14 118 11 [1,8,0,4,0,0,7,6,0,10,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d96940a49c9a241482c518828c2),(454,p 0x6cd5a8a94940a49c89e31482c418820c2),(455,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step37762 : Forces 14 118 11 [1,8,0,4,0,0,7,6,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step20353 : Forces 14 118 10 [1,8,0,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37757⟩, True.intro⟩, step37758⟩, step37759⟩, True.intro⟩, True.intro⟩, step37760⟩, step37761⟩, step37762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10812 : Forces 14 118 9 [1,8,0,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20353
  decide +kernel

theorem step10813 : Forces 14 118 9 [1,0,8,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0xdb6d96940a49c9a2394818a3162882),(340,p 0xdb6a94940949c89e314814a3122082),(340,p 0x6db54a4a04a4e44f18a4122082),(243,p 0x6d55494a04a4e44d14a4122082),(97,p 0x36aa64a5034b14a4122082)] ?_
  decide +kernel

theorem step10814 : Forces 14 118 9 [1,0,0,4,8,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(64,p 0xdb6d98940a49c992628931089a3082),(700,p 0xdb6d96940a49c99062873106962882),(191,p 0xdb6a94940949c89062873105962882),(383,p 0x36a92948631838a1082)] ?_
  decide +kernel

theorem step10815 : Forces 14 118 9 [1,0,0,4,0,8,7,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step10816 : Forces 14 118 9 [1,0,0,4,0,0,7,6,8,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10817 : Forces 14 118 9 [1,0,0,4,0,0,7,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d281493934472906962882),(1,p 0xd9ab51529281293913c62904922082)] ?_
  decide +kernel

theorem step10818 : Forces 14 118 9 [1,0,0,4,0,0,7,6,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step4623 : Forces 14 118 8 [1,0,0,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10812⟩, step10813⟩, True.intro⟩, step10814⟩, step10815⟩, True.intro⟩, True.intro⟩, step10816⟩, step10817⟩, step10818⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
