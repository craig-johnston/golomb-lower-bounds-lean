import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6140 : Forces 14 118 9 [1,3,0,0,0,0,0,0,0,6,0,2,5] [8] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step6141 : Forces 14 118 9 [1,3,8,0,0,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 25 [(1,p 0x1b356a36baaaa278c41852082902),(1,p 0x1b356a36aaa8a268a41852082902),(1,p 0x1b356a2aaa289e58841842082102),(1,p 0x2279a294a)] ?_
  decide +kernel

theorem step6142 : Forces 14 118 9 [1,3,0,8,0,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step13004 : Forces 14 118 10 [1,3,0,0,8,0,0,0,0,6,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step13005 : Forces 14 118 10 [1,3,9,0,8,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step13006 : Forces 14 118 10 [1,3,0,9,8,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d54c8314398834518828c2),(1,p 0xd9ab515553447314318824418820c2)] ?_
  decide +kernel

theorem step24386 : Forces 14 118 11 [1,3,0,0,8,9,0,0,0,6,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step24387 : Forces 14 118 11 [1,3,10,0,8,9,0,0,0,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daaa90730839468a41852082902),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step24388 : Forces 14 118 11 [1,3,0,10,8,9,0,0,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daea92730839439c834518828c2),(1,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step45170 : Forces 14 118 12 [1,3,0,0,8,9,10,0,0,6,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step83732 : Forces 14 118 13 [1,3,11,0,8,9,10,0,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step83733 : Forces 14 118 13 [1,3,11,12,8,9,10,0,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step131261 : Forces 14 118 14 [1,3,11,0,8,9,10,12,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131262 : Forces 14 118 14 [1,3,11,13,8,9,10,12,0,6,0,2,5] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step131263 : Forces 14 118 14 [1,3,11,0,8,9,10,12,13,6,0,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131264 : Forces 14 118 14 [1,3,11,0,8,9,10,12,0,6,13,2,5] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step83734 : Forces 14 118 13 [1,3,11,0,8,9,10,12,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131263⟩, True.intro⟩, step131264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83735 : Forces 14 118 13 [1,3,11,0,8,9,10,0,12,6,0,2,5] [] Required := by
  refine priced 10000 [(541,p 0x1b356a1ab495290712830841478a41852082902),(540,p 0x1b356a1ab495290712830841468a41852082102),(270,p 0x16b5884202108)] ?_
  decide +kernel

theorem step83736 : Forces 14 118 13 [1,3,11,0,8,9,10,0,0,6,12,2,5] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step45171 : Forces 14 118 12 [1,3,11,0,8,9,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83734⟩, step83735⟩, True.intro⟩, step83736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45172 : Forces 14 118 12 [1,3,0,11,8,9,10,0,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step83737 : Forces 14 118 13 [1,3,0,0,8,9,10,11,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131265 : Forces 14 118 14 [1,3,12,0,8,9,10,11,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131266 : Forces 14 118 14 [1,3,12,13,8,9,10,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step131267 : Forces 14 118 14 [1,3,12,0,8,9,10,11,13,6,0,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131268 : Forces 14 118 14 [1,3,12,0,8,9,10,11,0,6,13,2,5] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step83738 : Forces 14 118 13 [1,3,12,0,8,9,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131267⟩, True.intro⟩, step131268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83739 : Forces 14 118 13 [1,3,0,12,8,9,10,11,0,6,0,2,5] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step83740 : Forces 14 118 13 [1,3,0,0,8,9,10,11,12,6,0,2,5] [] Required := by
  refine priced 10000 [(541,p 0x1b356a1ab48f2c518828c2),(540,p 0x1b356a1ab48d2c518820c2),(270,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step83741 : Forces 14 118 13 [1,3,0,0,8,9,10,11,0,6,12,2,5] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step45173 : Forces 14 118 12 [1,3,0,0,8,9,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83738⟩, step83739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83740⟩, True.intro⟩, step83741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45174 : Forces 14 118 12 [1,3,0,0,8,9,10,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step45175 : Forces 14 118 12 [1,3,0,0,8,9,10,0,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step24389 : Forces 14 118 11 [1,3,0,0,8,9,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step45170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45171⟩, step45172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45173⟩, step45174⟩, True.intro⟩, step45175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45176 : Forces 14 118 12 [1,3,0,0,8,9,0,10,0,6,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83742 : Forces 14 118 13 [1,3,11,0,8,9,0,10,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83743 : Forces 14 118 13 [1,3,11,12,8,9,0,10,0,6,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131269 : Forces 14 118 14 [1,3,11,0,8,9,12,10,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131270 : Forces 14 118 14 [1,3,11,13,8,9,12,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step131271 : Forces 14 118 14 [1,3,11,0,8,9,12,10,13,6,0,2,5] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step131272 : Forces 14 118 14 [1,3,11,0,8,9,12,10,0,6,13,2,5] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step83744 : Forces 14 118 13 [1,3,11,0,8,9,12,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131271⟩, True.intro⟩, step131272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83745 : Forces 14 118 13 [1,3,11,0,8,9,0,10,12,6,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83746 : Forces 14 118 13 [1,3,11,0,8,9,0,10,0,6,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45177 : Forces 14 118 12 [1,3,11,0,8,9,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83743⟩, True.intro⟩, True.intro⟩, step83744⟩, True.intro⟩, step83745⟩, True.intro⟩, step83746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45178 : Forces 14 118 12 [1,3,0,11,8,9,0,10,0,6,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step83747 : Forces 14 118 13 [1,3,0,0,8,9,11,10,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131273 : Forces 14 118 14 [1,3,12,0,8,9,11,10,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131274 : Forces 14 118 14 [1,3,12,13,8,9,11,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step131275 : Forces 14 118 14 [1,3,12,0,8,9,11,10,13,6,0,2,5] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a078c41862083102),(188,p 0x6cb5a82108),(189,p 0x5ad6)] ?_
  decide +kernel

theorem step131276 : Forces 14 118 14 [1,3,12,0,8,9,11,10,0,6,13,2,5] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step83748 : Forces 14 118 13 [1,3,12,0,8,9,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131275⟩, True.intro⟩, step131276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83749 : Forces 14 118 13 [1,3,0,12,8,9,11,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step83750 : Forces 14 118 13 [1,3,0,0,8,9,11,10,12,6,0,2,5] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step83751 : Forces 14 118 13 [1,3,0,0,8,9,11,10,0,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step45179 : Forces 14 118 12 [1,3,0,0,8,9,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83748⟩, step83749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83750⟩, True.intro⟩, step83751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45180 : Forces 14 118 12 [1,3,0,0,8,9,0,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step45181 : Forces 14 118 12 [1,3,0,0,8,9,0,10,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step24390 : Forces 14 118 11 [1,3,0,0,8,9,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step45176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45177⟩, step45178⟩, True.intro⟩, True.intro⟩, step45179⟩, True.intro⟩, step45180⟩, True.intro⟩, step45181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24391 : Forces 14 118 11 [1,3,0,0,8,9,0,0,10,6,0,2,5] [] Required := by
  refine priced 10001 [(893,p 0x6cd5a86ad25d524e610728f34518828c2),(178,p 0x366ad45511ce60e72891c318818c2),(358,p 0x44739c18c6)] ?_
  decide +kernel

theorem step24392 : Forces 14 118 11 [1,3,0,0,8,9,0,0,0,6,10,2,5] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step13007 : Forces 14 118 10 [1,3,0,0,8,9,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step24386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24387⟩, step24388⟩, True.intro⟩, True.intro⟩, step24389⟩, step24390⟩, step24391⟩, True.intro⟩, step24392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13008 : Forces 14 118 10 [1,3,0,0,8,0,9,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(676,p 0xd9ab51b54a41c990628f2c518828c2),(135,p 0xd9ab51b54a41c990628d2c518828c2),(135,p 0xd9ab51954a41c890628d2c518828c2),(270,p 0xd9ab5154c841c88e628b24318818c2),(406,p 0x10840631818c6),(135,p 0x8420318c)] ?_
  decide +kernel

theorem step13009 : Forces 14 118 10 [1,3,0,0,8,0,0,9,0,6,0,2,5] [] Required := by
  refine priced 50 [(1,p 0xd9ab51b31282a990628f34518828c2),(1,p 0xd9ab51b29282a990628d2c518828c2),(3,p 0xd9ab51929282a890628d2c518828c2),(1,p 0xd9ab51529282288e628b24318818c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step13010 : Forces 14 118 10 [1,3,0,0,8,0,0,0,9,6,0,2,5] [] Required := by
  refine priced 119 [(2,p 0xd9ab50d5a4caaa92628f34518828c2),(6,p 0xd9ab50d5a4baa992628f34518828c2),(3,p 0xd9ab50d5a4aa6890628d2c518828c2),(2,p 0x6cc5a89a278e628b1c318818c2)] ?_
  decide +kernel

theorem step13011 : Forces 14 118 10 [1,3,0,0,8,0,0,0,0,6,9,2,5] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step6143 : Forces 14 118 9 [1,3,0,0,8,0,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step13004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13005⟩, step13006⟩, True.intro⟩, step13007⟩, step13008⟩, step13009⟩, step13010⟩, True.intro⟩, step13011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13012 : Forces 14 118 10 [1,3,0,0,0,8,0,0,0,6,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13013 : Forces 14 118 10 [1,3,9,0,0,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 10003 [(313,p 0xd9ab51b5d524e62278c41862083102),(625,p 0xd9ab51755320e61e68841842082102),(312,p 0xd9ab51555320e61e68841842082102),(312,p 0x18b59544f1ce61a2108),(625,p 0x1344739c294a)] ?_
  decide +kernel

theorem step13014 : Forces 14 118 10 [1,3,0,9,0,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 10002 [(192,p 0xd9ab51b65528e62641483c618830c2),(96,p 0xd9ab51b5d528e622414834618830c2),(97,p 0xd9ab51b5d524e622394834618830c2),(769,p 0xd9ab51755320e61e314824418820c2),(96,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step24393 : Forces 14 118 11 [1,3,0,0,9,8,0,0,0,6,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step24394 : Forces 14 118 11 [1,3,10,0,9,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6cd5a8db2a94730839478c41862083102),(1,p 0x6cd5a8caa990730839468a41852082902),(2,p 0x6cd5a8aaa890730739458841842082102),(1,p 0x62d65513c73982108),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step24395 : Forces 14 118 11 [1,3,0,10,9,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daea92730839439c834518828c2),(1,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step45182 : Forces 14 118 12 [1,3,0,0,9,8,10,0,0,6,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step83752 : Forces 14 118 13 [1,3,11,0,9,8,10,0,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step83753 : Forces 14 118 13 [1,3,11,12,9,8,10,0,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step131277 : Forces 14 118 14 [1,3,11,0,9,8,10,12,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131278 : Forces 14 118 14 [1,3,11,13,9,8,10,12,0,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step131279 : Forces 14 118 14 [1,3,11,0,9,8,10,12,13,6,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step131280 : Forces 14 118 14 [1,3,11,0,9,8,10,12,0,6,13,2,5] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step83754 : Forces 14 118 13 [1,3,11,0,9,8,10,12,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131279⟩, True.intro⟩, step131280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83755 : Forces 14 118 13 [1,3,11,0,9,8,10,0,12,6,0,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step83756 : Forces 14 118 13 [1,3,11,0,9,8,10,0,0,6,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45183 : Forces 14 118 12 [1,3,11,0,9,8,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83754⟩, step83755⟩, True.intro⟩, step83756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45184 : Forces 14 118 12 [1,3,0,11,9,8,10,0,0,6,0,2,5] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a34618830c2),(32,p 0x1b356a36c96838a418520a34618830c2),(21,p 0x1b356a36c96838a418520a34618828c2),(9,p 0x1b356a36c94838a418420a34618828c2),(22,p 0x1b356a36b94838a418420a34618828c2),(9,p 0x1b356a36b948389418420a34618828c2),(459,p 0x1b356a36b948389418420a34518828c2),(31,p 0x1b356a36a948389418420a34518828c2),(70,p 0x1b356a2ea948388418420a2c518828c2),(237,p 0xd9ab51554941c420c24418820c2),(343,p 0xd9ab51554841c420c24418818c2),(57,p 0x2a42101c318818c2)] ?_
  decide +kernel

theorem step83757 : Forces 14 118 13 [1,3,0,0,9,8,10,11,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131281 : Forces 14 118 14 [1,3,12,0,9,8,10,11,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131282 : Forces 14 118 14 [1,3,12,13,9,8,10,11,0,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step131283 : Forces 14 118 14 [1,3,12,0,9,8,10,11,13,6,0,2,5] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a078c41862083102),(188,p 0x6cc5a82108)] ?_
  decide +kernel

theorem step131284 : Forces 14 118 14 [1,3,12,0,9,8,10,11,0,6,13,2,5] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step83758 : Forces 14 118 13 [1,3,12,0,9,8,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131283⟩, True.intro⟩, step131284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83759 : Forces 14 118 13 [1,3,0,12,9,8,10,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step83760 : Forces 14 118 13 [1,3,0,0,9,8,10,11,12,6,0,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step83761 : Forces 14 118 13 [1,3,0,0,9,8,10,11,0,6,12,2,5] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step45185 : Forces 14 118 12 [1,3,0,0,9,8,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83758⟩, step83759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83760⟩, True.intro⟩, step83761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45186 : Forces 14 118 12 [1,3,0,0,9,8,10,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step45187 : Forces 14 118 12 [1,3,0,0,9,8,10,0,0,6,11,2,5] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step24396 : Forces 14 118 11 [1,3,0,0,9,8,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step45182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45183⟩, step45184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45185⟩, step45186⟩, True.intro⟩, step45187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45188 : Forces 14 118 12 [1,3,0,0,9,8,0,10,0,6,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83762 : Forces 14 118 13 [1,3,11,0,9,8,0,10,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83763 : Forces 14 118 13 [1,3,11,12,9,8,0,10,0,6,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131285 : Forces 14 118 14 [1,3,11,0,9,8,12,10,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131286 : Forces 14 118 14 [1,3,11,13,9,8,12,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step131287 : Forces 14 118 14 [1,3,11,0,9,8,12,10,13,6,0,2,5] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step131288 : Forces 14 118 14 [1,3,11,0,9,8,12,10,0,6,13,2,5] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step83764 : Forces 14 118 13 [1,3,11,0,9,8,12,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131287⟩, True.intro⟩, step131288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83765 : Forces 14 118 13 [1,3,11,0,9,8,0,10,12,6,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83766 : Forces 14 118 13 [1,3,11,0,9,8,0,10,0,6,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45189 : Forces 14 118 12 [1,3,11,0,9,8,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83763⟩, True.intro⟩, True.intro⟩, step83764⟩, True.intro⟩, step83765⟩, True.intro⟩, step83766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45190 : Forces 14 118 12 [1,3,0,11,9,8,0,10,0,6,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step83767 : Forces 14 118 13 [1,3,0,0,9,8,11,10,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131289 : Forces 14 118 14 [1,3,12,0,9,8,11,10,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131290 : Forces 14 118 14 [1,3,12,13,9,8,11,10,0,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step131291 : Forces 14 118 14 [1,3,12,0,9,8,11,10,13,6,0,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131292 : Forces 14 118 14 [1,3,12,0,9,8,11,10,0,6,13,2,5] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step83768 : Forces 14 118 13 [1,3,12,0,9,8,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131291⟩, True.intro⟩, step131292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83769 : Forces 14 118 13 [1,3,0,12,9,8,11,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step83770 : Forces 14 118 13 [1,3,0,0,9,8,11,10,12,6,0,2,5] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step83771 : Forces 14 118 13 [1,3,0,0,9,8,11,10,0,6,12,2,5] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step45191 : Forces 14 118 12 [1,3,0,0,9,8,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83768⟩, step83769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83770⟩, True.intro⟩, step83771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45192 : Forces 14 118 12 [1,3,0,0,9,8,0,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step45193 : Forces 14 118 12 [1,3,0,0,9,8,0,10,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step24397 : Forces 14 118 11 [1,3,0,0,9,8,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step45188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45189⟩, step45190⟩, True.intro⟩, True.intro⟩, step45191⟩, True.intro⟩, step45192⟩, True.intro⟩, step45193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24398 : Forces 14 118 11 [1,3,0,0,9,8,0,0,10,6,0,2,5] [] Required := by
  refine priced 10001 [(893,p 0x6cd5a86ad25d524e610728f34518828c2),(178,p 0x366ad45511ce60e72891c318818c2),(358,p 0x44739c18c6)] ?_
  decide +kernel

theorem step24399 : Forces 14 118 11 [1,3,0,0,9,8,0,0,0,6,10,2,5] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step13015 : Forces 14 118 10 [1,3,0,0,9,8,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step24393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24394⟩, step24395⟩, True.intro⟩, True.intro⟩, step24396⟩, step24397⟩, step24398⟩, True.intro⟩, step24399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24400 : Forces 14 118 11 [1,3,0,0,0,8,9,0,0,6,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step24401 : Forces 14 118 11 [1,3,10,0,0,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8daa520e25062278c41852082902),(454,p 0x6cd5a8baa4a0e21061e68841842082102),(455,p 0x6cd5a8aaa420e21061e58841842082102),(909,p 0x4c8420294a)] ?_
  decide +kernel

theorem step24402 : Forces 14 118 11 [1,3,0,10,0,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394834518828c2),(1,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45194 : Forces 14 118 12 [1,3,0,0,10,8,9,0,0,6,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step83772 : Forces 14 118 13 [1,3,11,0,10,8,9,0,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step83773 : Forces 14 118 13 [1,3,11,12,10,8,9,0,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step131293 : Forces 14 118 14 [1,3,11,0,10,8,9,12,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131294 : Forces 14 118 14 [1,3,11,13,10,8,9,12,0,6,0,2,5] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step131295 : Forces 14 118 14 [1,3,11,0,10,8,9,12,13,6,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step131296 : Forces 14 118 14 [1,3,11,0,10,8,9,12,0,6,13,2,5] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step83774 : Forces 14 118 13 [1,3,11,0,10,8,9,12,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131295⟩, True.intro⟩, step131296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83775 : Forces 14 118 13 [1,3,11,0,10,8,9,0,12,6,0,2,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step83776 : Forces 14 118 13 [1,3,11,0,10,8,9,0,0,6,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45195 : Forces 14 118 12 [1,3,11,0,10,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83774⟩, step83775⟩, True.intro⟩, step83776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45196 : Forces 14 118 12 [1,3,0,11,10,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a34618830c2),(32,p 0x1b356a36c96838a418520a34618830c2),(21,p 0x1b356a36c96838a418520a34618828c2),(9,p 0x1b356a36c94838a418420a34618828c2),(22,p 0x1b356a36b94838a418420a34618828c2),(9,p 0x1b356a36b948389418420a34618828c2),(459,p 0x1b356a36b948389418420a34518828c2),(31,p 0x1b356a36a948389418420a34518828c2),(70,p 0x1b356a2ea948388418420a2c518828c2),(237,p 0xd9ab51554941c420c24418820c2),(343,p 0xd9ab51554841c420c24418818c2),(57,p 0x2a42101c318818c2)] ?_
  decide +kernel

theorem step83777 : Forces 14 118 13 [1,3,0,0,10,8,9,11,0,6,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131297 : Forces 14 118 14 [1,3,12,0,10,8,9,11,0,6,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131298 : Forces 14 118 14 [1,3,12,13,10,8,9,11,0,6,0,2,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step131299 : Forces 14 118 14 [1,3,12,0,10,8,9,11,13,6,0,2,5] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab48b5a078c41852082902),(555,p 0xd9ab50c5a468a41842082102)] ?_
  decide +kernel

theorem step131300 : Forces 14 118 14 [1,3,12,0,10,8,9,11,0,6,13,2,5] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step83778 : Forces 14 118 13 [1,3,12,0,10,8,9,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step131297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131299⟩, True.intro⟩, step131300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83779 : Forces 14 118 13 [1,3,0,12,10,8,9,11,0,6,0,2,5] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step83780 : Forces 14 118 13 [1,3,0,0,10,8,9,11,12,6,0,2,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step83781 : Forces 14 118 13 [1,3,0,0,10,8,9,11,0,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step45197 : Forces 14 118 12 [1,3,0,0,10,8,9,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step83777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83778⟩, step83779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83780⟩, True.intro⟩, step83781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45198 : Forces 14 118 12 [1,3,0,0,10,8,9,0,11,6,0,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step45199 : Forces 14 118 12 [1,3,0,0,10,8,9,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step24403 : Forces 14 118 11 [1,3,0,0,10,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step45194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45195⟩, step45196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45197⟩, step45198⟩, True.intro⟩, step45199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24404 : Forces 14 118 11 [1,3,0,0,0,8,9,10,0,6,0,2,5] [] Required := by
  refine priced 9999 [(230,p 0x6cd5a8d98940a49c524c4cf34618830c2),(172,p 0x6cd5a8c94940a49c4a4c44d24418820c2),(977,p 0x366ad454a4a04a4e3cd24418820c2),(115,p 0x316b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step24405 : Forces 14 118 11 [1,3,0,0,0,8,9,0,10,6,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24406 : Forces 14 118 11 [1,3,0,0,0,8,9,0,0,6,10,2,5] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step13016 : Forces 14 118 10 [1,3,0,0,0,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step24400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24401⟩, step24402⟩, step24403⟩, True.intro⟩, True.intro⟩, step24404⟩, step24405⟩, True.intro⟩, step24406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13017 : Forces 14 118 10 [1,3,0,0,0,8,0,9,0,6,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b35282a51cc4cf34618830c2),(667,p 0xd9ab51529282641cc3cd24418820c2),(333,p 0xd9ab51529282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step13018 : Forces 14 118 10 [1,3,0,0,0,8,0,0,9,6,0,2,5] [] Required := by
  refine priced 33 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50c5a4aa641cc3cd24418820c2),(1,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13019 : Forces 14 118 10 [1,3,0,0,0,8,0,0,0,6,9,2,5] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6144 : Forces 14 118 9 [1,3,0,0,0,8,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step13012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13013⟩, step13014⟩, step13015⟩, True.intro⟩, step13016⟩, step13017⟩, step13018⟩, True.intro⟩, step13019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6145 : Forces 14 118 9 [1,3,0,0,0,0,8,0,0,6,0,2,5] [] Required := by
  refine priced 10001 [(727,p 0x1b356a36a94839344f2c518828c2),(182,p 0x1b356a2ea9283913cd24418820c2),(182,p 0x1b356a2aa9283913cb24418820c2),(91,p 0x1b356a2aa9083913cb24418820c2),(91,p 0x1b356a2aa9083913cb24318818c2),(363,p 0x421034529418c6)] ?_
  decide +kernel

theorem step13020 : Forces 14 118 10 [1,3,0,0,0,0,0,8,0,6,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step13021 : Forces 14 118 10 [1,3,9,0,0,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 20 [(1,p 0xd9ab51929282689e68a41852082902),(1,p 0xd9ab51529282689e68841842082102),(1,p 0xd9ab51529282289a58841842082102),(4,p 0x94a479a294a)] ?_
  decide +kernel

theorem step13022 : Forces 14 118 10 [1,3,0,9,0,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 9999 [(152,p 0xd9ab51b35282aaa6414834618830c2),(272,p 0xd9ab51b35282a9a2414834518828c2),(91,p 0xd9ab51529282a8a231482c518828c2),(273,p 0xd9ab51529282689e31482c418820c2),(182,p 0xd9ab51529282689e314824418820c2),(272,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step24407 : Forces 14 118 11 [1,3,0,0,9,0,0,8,0,6,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24408 : Forces 14 118 11 [1,3,10,0,9,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 9999 [(222,p 0x6cd5a8d9894154c831468a41852082902),(445,p 0x6cd5a8c9494154c831468a41852082902),(333,p 0x6cd5a8a94941344731468a41842082102),(333,p 0x6cd5a8a94941344731458841842082102)] ?_
  decide +kernel

theorem step24409 : Forces 14 118 11 [1,3,0,10,9,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step45200 : Forces 14 118 12 [1,3,0,0,9,10,0,8,0,6,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step45201 : Forces 14 118 12 [1,3,11,0,9,10,0,8,0,6,0,2,5] [] Required := by
  refine priced 41 [(1,p 0x366ad46cc4a0a92730839468a41852082902),(3,p 0x366ad464a4a0a90730839468a41852082902),(1,p 0x366ad454a4a0990730739458841842082102)] ?_
  decide +kernel

theorem step45202 : Forces 14 118 12 [1,3,0,11,9,10,0,8,0,6,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step45203 : Forces 14 118 12 [1,3,0,0,9,10,11,8,0,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step45204 : Forces 14 118 12 [1,3,0,0,9,10,0,8,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step45205 : Forces 14 118 12 [1,3,0,0,9,10,0,8,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step24410 : Forces 14 118 11 [1,3,0,0,9,10,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step45200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45201⟩, step45202⟩, True.intro⟩, True.intro⟩, step45203⟩, True.intro⟩, step45204⟩, True.intro⟩, step45205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24411 : Forces 14 118 11 [1,3,0,0,9,0,10,8,0,6,0,2,5] [] Required := by
  refine priced 9998 [(435,p 0x6cd5a8c94940a49c890628d2c518828c2),(435,p 0x6cd5a8c94940a49c890628d2c418820c2),(434,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step24412 : Forces 14 118 11 [1,3,0,0,9,0,0,8,10,6,0,2,5] [] Required := by
  refine priced 10004 [(323,p 0x6cd5a86ad235682aa92628f34618830c2),(242,p 0x6cd5a86ad235682a990628d2c518828c2),(403,p 0x366ad431692a990628d2c518828c2),(322,p 0x3c631818c6)] ?_
  decide +kernel

theorem step24413 : Forces 14 118 11 [1,3,0,0,9,0,0,8,0,6,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step13023 : Forces 14 118 10 [1,3,0,0,9,0,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step24407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24408⟩, step24409⟩, True.intro⟩, step24410⟩, step24411⟩, True.intro⟩, step24412⟩, True.intro⟩, step24413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13024 : Forces 14 118 10 [1,3,0,0,0,9,0,8,0,6,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b35282a51cc4cf34618830c2),(667,p 0xd9ab51529282641cc3cd24418820c2),(333,p 0xd9ab51529282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step13025 : Forces 14 118 10 [1,3,0,0,0,0,9,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(357,p 0xd9ab519292814939344f2c518828c2),(357,p 0xd9ab519292814939344d2c418820c2),(357,p 0xd9ab51529281293913cd24418820c2),(358,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step13026 : Forces 14 118 10 [1,3,0,0,0,0,0,8,9,6,0,2,5] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13027 : Forces 14 118 10 [1,3,0,0,0,0,0,8,0,6,9,2,5] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6146 : Forces 14 118 9 [1,3,0,0,0,0,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step13020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13021⟩, step13022⟩, step13023⟩, step13024⟩, step13025⟩, True.intro⟩, step13026⟩, True.intro⟩, step13027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6147 : Forces 14 118 9 [1,3,0,0,0,0,0,0,8,6,0,2,5] [] Required := by
  refine priced 10001 [(135,p 0x1b356a1ab49955544f34518828c2),(676,p 0x1b356a1ab49755344f34518828c2),(135,p 0x1b356a1ab4975533cd2c418820c2),(135,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

theorem step6148 : Forces 14 118 9 [1,3,0,0,0,0,0,0,0,6,8,2,5] [] Required := by
  refine priced 58 [(4,p 0x6d755344f34518828c2),(2,p 0x5554d13cd24418820c2),(2,p 0x4d344f3491c318818c2)] ?_
  decide +kernel

theorem step2563 : Forces 14 118 8 [1,3,0,0,0,0,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step6140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6141⟩, step6142⟩, step6143⟩, step6144⟩, step6145⟩, step6146⟩, step6147⟩, True.intro⟩, step6148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1368 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,6,0,2,5] [] Required := by
  refine advance 11 13 ?_ step2563
  decide +kernel

theorem step1369 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,0,6,2,5] [] Required := by
  refine priced 10000 [(333,p 0x1b6554d13cd2c518828c2),(667,p 0x1b6554d13cd24418820c2),(1000,p 0x174d344f34b1c318818c2),(1000,p 0x2689e6962108)] ?_
  decide +kernel

theorem step122 : Forces 14 118 4 [1,0,3,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(30,p 0x366b586db6db5554cf1c831a3082),(31,p 0x366b586db6d75554cf1c831a3082),(427,p 0x366b586db6d555344d1883162882),(183,p 0x366b586db6554d344d1883162882),(183,p 0x366b586db5554d144b1483122082),(122,p 0x366b586db5554d13cb1483122082),(365,p 0x366b586d755344f34910830e1882),(244,p 0x366b586d555344f34910830e1882),(61,p 0xd9ad6154d13cd14a50e1882),(366,p 0x6b5a)] ?_
  decide +kernel

theorem step123 : Forces 14 118 4 [1,0,0,3,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(417,p 0x366b586db6d95534482906962882),(416,p 0x366b586db6554d33c72905922082),(417,p 0x366b586d95534d13462905922082),(833,p 0x1b35ac0a1082)] ?_
  decide +kernel

end Pure14L118
