import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8640 : Forces 14 118 9 [1,4,0,3,0,7,0,0,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e622394834518828c2),(2,p 0x366b166d555320e61e314824418820c2),(2,p 0xd9ac5954d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8641 : Forces 14 118 9 [1,4,8,3,0,7,0,0,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b36daea9273111ca40c51852882942),(2,p 0x366b166d555320e61e3148),(2,p 0xd9ac5954d3447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8642 : Forces 14 118 9 [1,4,0,3,8,7,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36daea92730839441c834618830c2),(645,p 0x1b358b36daea92730839439c834518828c2),(162,p 0x1b358b36baa992730839439c834518828c2),(322,p 0x358c2239ce),(162,p 0xc6304210)] ?_
  decide +kernel

theorem step8643 : Forces 14 118 9 [1,4,0,3,0,7,8,0,0,0,6,0,2] [] Required := by
  refine priced 9997 [(57,p 0x1b358b36db66a0e2d062649483c718838c2),(518,p 0x1b358b36baa4a0e25061e394824418820c2),(776,p 0x1b358b36ba64a0e21061e394824418820c2),(229,p 0x1b358b2eaa64a0e21061e314824418820c2),(202,p 0x358c264210),(229,p 0xc6304a52)] ?_
  decide +kernel

theorem step8644 : Forces 14 118 9 [1,4,0,3,0,7,0,8,0,0,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x1b358b36d98941524e622414834618830c2),(1,p 0x1b358b36b94941324e61e39482c418820c2),(2,p 0x1b358b36b94941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step8645 : Forces 14 118 9 [1,4,0,3,0,7,0,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1b358b366a925d324e61e394834518828c2),(833,p 0x1b358b365a9255324e61e39482c418820c2),(833,p 0xc6304210)] ?_
  decide +kernel

theorem step8646 : Forces 14 118 9 [1,4,0,3,0,7,0,0,0,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b5d524e622394834518828c2),(1,p 0x1b358b1ac51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step17806 : Forces 14 118 10 [1,4,0,3,0,7,0,0,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step17807 : Forces 14 118 10 [1,4,9,3,0,7,0,0,0,0,6,8,2] [] Required := by
  refine collision 1 4 10 13 16 ?_
  decide +kernel

theorem step17808 : Forces 14 118 10 [1,4,0,3,9,7,0,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step17809 : Forces 14 118 10 [1,4,0,3,0,7,9,0,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step63948 : Forces 14 118 12 [1,4,0,3,0,7,0,9,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63949 : Forces 14 118 12 [1,4,11,3,0,7,0,9,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step63950 : Forces 14 118 12 [1,4,0,3,11,7,0,9,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step63951 : Forces 14 118 12 [1,4,0,3,0,7,11,9,0,0,6,8,2] [] Required := by
  refine priced 7 [(1,p 0x1b5ca4a04a4e25261e39482c418820c2)] ?_
  decide +kernel

theorem step110890 : Forces 14 118 13 [1,4,0,3,0,7,0,9,11,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110891 : Forces 14 118 13 [1,4,12,3,0,7,0,9,11,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step110892 : Forces 14 118 13 [1,4,0,3,12,7,0,9,11,0,6,8,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step149561 : Forces 14 118 14 [1,4,0,3,0,7,12,9,11,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149562 : Forces 14 118 14 [1,4,13,3,0,7,12,9,11,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step149563 : Forces 14 118 14 [1,4,0,3,13,7,12,9,11,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step149564 : Forces 14 118 14 [1,4,0,3,0,7,12,9,11,13,6,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110893 : Forces 14 118 13 [1,4,0,3,0,7,12,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step149561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149562⟩, True.intro⟩, step149563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110894 : Forces 14 118 13 [1,4,0,3,0,7,0,9,11,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63952 : Forces 14 118 12 [1,4,0,3,0,7,0,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step110890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110891⟩, True.intro⟩, step110892⟩, True.intro⟩, step110893⟩, True.intro⟩, True.intro⟩, step110894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63953 : Forces 14 118 12 [1,4,0,3,0,7,0,9,0,11,6,8,2] [] Required := by
  refine priced 10003 [(417,p 0xd9a941528e622414834618830c2),(833,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step33435 : Forces 14 118 11 [1,4,0,3,0,7,0,9,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step63948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63949⟩, True.intro⟩, step63950⟩, True.intro⟩, step63951⟩, True.intro⟩, step63952⟩, step63953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17810 : Forces 14 118 10 [1,4,0,3,0,7,0,9,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step33435
  decide +kernel

theorem step17811 : Forces 14 118 10 [1,4,0,3,0,7,0,0,9,0,6,8,2] [] Required := by
  refine priced 10004 [(426,p 0x366a925d324e622394834518828c2),(638,p 0x365a9255324e61e39482c418820c2),(213,p 0x365a924d320e61a314824418820c2),(638,p 0x4210)] ?_
  decide +kernel

theorem step17812 : Forces 14 118 10 [1,4,0,3,0,7,0,0,0,9,6,8,2] [] Required := by
  refine priced 10002 [(833,p 0x174d320e61e314824418820c2),(834,p 0x174d11ce61a314824418820c2),(2500,p 0x1344739c294a)] ?_
  decide +kernel

theorem step8647 : Forces 14 118 9 [1,4,0,3,0,7,0,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step17806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17807⟩, True.intro⟩, step17808⟩, True.intro⟩, step17809⟩, step17810⟩, step17811⟩, step17812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3570 : Forces 14 118 8 [1,4,0,3,0,7,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step8640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8641⟩, True.intro⟩, step8642⟩, True.intro⟩, step8643⟩, step8644⟩, step8645⟩, step8646⟩, True.intro⟩, step8647⟩, True.intro⟩
  decide +kernel

theorem step8648 : Forces 14 118 9 [1,4,0,3,0,0,7,0,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c9a2394834518828c2),(2,p 0x366b166d554941c89e314824418820c2),(2,p 0xd9ac5954d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8649 : Forces 14 118 9 [1,4,8,3,0,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b36dae520e4d11ca40c51852882942),(2,p 0x366b166d554941c89e3148),(2,p 0xd9ac5954d321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8650 : Forces 14 118 9 [1,4,0,3,8,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(213,p 0x1b358b36dae520e4c9314418834518828c2),(213,p 0x1b358b36dae520e4c8314398834518828c2),(212,p 0x1b358b36dae520e4c831439882c518828c2),(426,p 0x1b358b36baa4a0e44831439882c518828c2),(213,p 0x358c264210)] ?_
  decide +kernel

theorem step8651 : Forces 14 118 9 [1,4,0,3,0,8,7,0,0,0,6,0,2] [] Required := by
  refine priced 9997 [(57,p 0x1b358b36db66a0e2d062649483c718838c2),(518,p 0x1b358b36baa4a0e25061e394824418820c2),(776,p 0x1b358b36ba64a0e21061e394824418820c2),(229,p 0x1b358b2eaa64a0e21061e314824418820c2),(202,p 0x358c264210),(229,p 0xc6304a52)] ?_
  decide +kernel

theorem step8652 : Forces 14 118 9 [1,4,0,3,0,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(333,p 0x1b358b36d96940a49c9a241482c518828c2),(334,p 0x1b358b36c96940a49c9a239482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a314824418820c2)] ?_
  decide +kernel

theorem step8653 : Forces 14 118 9 [1,4,0,3,0,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 10003 [(313,p 0x1b358b366a925ca41c9a2414834518828c2),(312,p 0x1b358b366a925ca41c99e39482c518828c2),(313,p 0x1b358b365a9254941c99e39482c418820c2),(312,p 0x1b358b2e52924c941c89a314824418820c2)] ?_
  decide +kernel

theorem step8654 : Forces 14 118 9 [1,4,0,3,0,0,7,0,0,8,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac51954941c89e39482c418820c2)] ?_
  decide +kernel

theorem step17813 : Forces 14 118 10 [1,4,0,3,0,0,7,0,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17814 : Forces 14 118 10 [1,4,9,3,0,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 1 4 10 13 16 ?_
  decide +kernel

theorem step17815 : Forces 14 118 10 [1,4,0,3,9,0,7,0,0,0,6,8,2] [] Required := by
  refine priced 10003 [(128,p 0x36dae520e4c8314418834518828c2),(641,p 0x36dae520e4c8314398834518828c2),(128,p 0x36baa4a0e4c831439882c518828c2),(129,p 0x36aa64a0e44731439882c518828c2),(128,p 0x4c8420318c)] ?_
  decide +kernel

theorem step17816 : Forces 14 118 10 [1,4,0,3,0,9,7,0,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step17817 : Forces 14 118 10 [1,4,0,3,0,0,7,9,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step63954 : Forces 14 118 12 [1,4,0,3,0,0,7,0,9,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step63955 : Forces 14 118 12 [1,4,11,3,0,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step63956 : Forces 14 118 12 [1,4,0,3,11,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step63957 : Forces 14 118 12 [1,4,0,3,0,11,7,0,9,0,6,8,2] [] Required := by
  refine priced 7 [(1,p 0x1b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step110895 : Forces 14 118 13 [1,4,0,3,0,0,7,11,9,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step110896 : Forces 14 118 13 [1,4,12,3,0,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step110897 : Forces 14 118 13 [1,4,0,3,12,0,7,11,9,0,6,8,2] [] Required := by
  refine priced 10003 [(769,p 0xd9aa48b520528e4c8314398834518828c2),(257,p 0x365a924c731439882c518828c2)] ?_
  decide +kernel

theorem step149565 : Forces 14 118 14 [1,4,0,3,0,12,7,11,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149566 : Forces 14 118 14 [1,4,13,3,0,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step149567 : Forces 14 118 14 [1,4,0,3,13,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step149568 : Forces 14 118 14 [1,4,0,3,0,12,7,11,9,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step110898 : Forces 14 118 13 [1,4,0,3,0,12,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step149565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149566⟩, True.intro⟩, step149567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110899 : Forces 14 118 13 [1,4,0,3,0,0,7,11,9,12,6,8,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63958 : Forces 14 118 12 [1,4,0,3,0,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step110895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110896⟩, True.intro⟩, step110897⟩, step110898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63959 : Forces 14 118 12 [1,4,0,3,0,0,7,0,9,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33436 : Forces 14 118 11 [1,4,0,3,0,0,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step63954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63955⟩, True.intro⟩, step63956⟩, step63957⟩, True.intro⟩, step63958⟩, True.intro⟩, step63959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17818 : Forces 14 118 10 [1,4,0,3,0,0,7,0,9,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step33436
  decide +kernel

theorem step17819 : Forces 14 118 10 [1,4,0,3,0,0,7,0,0,9,6,8,2] [] Required := by
  refine priced 10003 [(556,p 0x1b54941c89e314824418820c2),(1111,p 0x1754841c89e314824418820c2),(1111,p 0x8420294a)] ?_
  decide +kernel

theorem step8655 : Forces 14 118 9 [1,4,0,3,0,0,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step17813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17814⟩, True.intro⟩, step17815⟩, step17816⟩, True.intro⟩, step17817⟩, step17818⟩, step17819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3571 : Forces 14 118 8 [1,4,0,3,0,0,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step8648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8649⟩, True.intro⟩, step8650⟩, step8651⟩, True.intro⟩, step8652⟩, step8653⟩, step8654⟩, True.intro⟩, step8655⟩, True.intro⟩
  decide +kernel

theorem step8656 : Forces 14 118 9 [1,4,0,3,0,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a9a2394834518828c2),(2,p 0x366b166d529282689e314824418820c2),(2,p 0xd9ac5954c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8657 : Forces 14 118 9 [1,4,8,3,0,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b36d9694154d11ca40c51852882942),(2,p 0x366b166d529282689e3148),(2,p 0xd9ac5954c94a089e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8658 : Forces 14 118 9 [1,4,0,3,8,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 9999 [(333,p 0x1b358b36d9a94174c9314418834618830c2),(667,p 0x1b358b36b96941344831439882c518828c2),(333,p 0x1ac6094a439ce)] ?_
  decide +kernel

theorem step8659 : Forces 14 118 9 [1,4,0,3,0,8,0,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(625,p 0x1b358b36d96941524e622414834518828c2),(313,p 0x1b358b36b94941320e61a314824418820c2),(312,p 0x1b358b2ea92941320e61a314824418820c2)] ?_
  decide +kernel

theorem step8660 : Forces 14 118 9 [1,4,0,3,0,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(333,p 0x1b358b36d96940a49c9a241482c518828c2),(334,p 0x1b358b36c96940a49c9a239482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a314824418820c2)] ?_
  decide +kernel

theorem step8661 : Forces 14 118 9 [1,4,0,3,0,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 10005 [(233,p 0x1b358b366a9235482eaa6414834618830c2),(232,p 0x1b358b366a922d482a9a2394834518828c2),(233,p 0x1b358b366a922d482a99e39482c518828c2),(465,p 0xd9ac59729492689a314824418820c2)] ?_
  decide +kernel

theorem step8662 : Forces 14 118 9 [1,4,0,3,0,0,0,7,0,8,6,0,2] [] Required := by
  refine priced 10000 [(435,p 0x1b358b1ac51b35282a9a2414834518828c2),(145,p 0x1b358b1ac51729282689e31482c518828c2),(579,p 0x1b358b1ac51529282689e314824418820c2),(145,p 0x1b358b1ac51529282289e314824418820c2)] ?_
  decide +kernel

theorem step17820 : Forces 14 118 10 [1,4,0,3,0,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step17821 : Forces 14 118 10 [1,4,9,3,0,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 1 4 10 13 16 ?_
  decide +kernel

theorem step17822 : Forces 14 118 10 [1,4,0,3,9,0,0,7,0,0,6,8,2] [] Required := by
  refine priced 4999 [(345,p 0x36d9694154c8314398834518828c2),(172,p 0x36b9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step63960 : Forces 14 118 12 [1,4,0,3,0,9,0,7,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63961 : Forces 14 118 12 [1,4,11,3,0,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step63962 : Forces 14 118 12 [1,4,0,3,11,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step110900 : Forces 14 118 13 [1,4,0,3,0,9,11,7,0,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110901 : Forces 14 118 13 [1,4,12,3,0,9,11,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step110902 : Forces 14 118 13 [1,4,0,3,12,9,11,7,0,0,6,8,2] [] Required := by
  refine priced 8 [(1,p 0x36b96940949c4a4c2c518820c2)] ?_
  decide +kernel

theorem step149569 : Forces 14 118 14 [1,4,0,3,0,9,11,7,12,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149570 : Forces 14 118 14 [1,4,13,3,0,9,11,7,12,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step149571 : Forces 14 118 14 [1,4,0,3,13,9,11,7,12,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step149572 : Forces 14 118 14 [1,4,0,3,0,9,11,7,12,13,6,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step110903 : Forces 14 118 13 [1,4,0,3,0,9,11,7,12,0,6,8,2] [] Required := by
  refine splitGap ?_ step149569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149570⟩, True.intro⟩, step149571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110904 : Forces 14 118 13 [1,4,0,3,0,9,11,7,0,12,6,8,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63963 : Forces 14 118 12 [1,4,0,3,0,9,11,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step110900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110901⟩, True.intro⟩, step110902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110903⟩, step110904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110905 : Forces 14 118 13 [1,4,0,3,0,9,0,7,11,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110906 : Forces 14 118 13 [1,4,12,3,0,9,0,7,11,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step110907 : Forces 14 118 13 [1,4,0,3,12,9,0,7,11,0,6,8,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step149573 : Forces 14 118 14 [1,4,0,3,0,9,12,7,11,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149574 : Forces 14 118 14 [1,4,13,3,0,9,12,7,11,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step149575 : Forces 14 118 14 [1,4,0,3,13,9,12,7,11,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step149576 : Forces 14 118 14 [1,4,0,3,0,9,12,7,11,13,6,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step110908 : Forces 14 118 13 [1,4,0,3,0,9,12,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step149573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149574⟩, True.intro⟩, step149575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110909 : Forces 14 118 13 [1,4,0,3,0,9,0,7,11,12,6,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63964 : Forces 14 118 12 [1,4,0,3,0,9,0,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step110905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110906⟩, True.intro⟩, step110907⟩, True.intro⟩, step110908⟩, True.intro⟩, True.intro⟩, step110909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63965 : Forces 14 118 12 [1,4,0,3,0,9,0,7,0,11,6,8,2] [] Required := by
  refine priced 10003 [(417,p 0xd9a941528e622414834618830c2),(833,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step33437 : Forces 14 118 11 [1,4,0,3,0,9,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step63960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63961⟩, True.intro⟩, step63962⟩, True.intro⟩, step63963⟩, True.intro⟩, step63964⟩, step63965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17823 : Forces 14 118 10 [1,4,0,3,0,9,0,7,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step33437
  decide +kernel

theorem step17824 : Forces 14 118 10 [1,4,0,3,0,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step17825 : Forces 14 118 10 [1,4,0,3,0,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step17826 : Forces 14 118 10 [1,4,0,3,0,0,0,7,0,9,6,8,2] [] Required := by
  refine priced 10003 [(556,p 0x1b29282689e314824418820c2),(1111,p 0x1729282289e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step8663 : Forces 14 118 9 [1,4,0,3,0,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step17820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17821⟩, True.intro⟩, step17822⟩, step17823⟩, step17824⟩, True.intro⟩, step17825⟩, step17826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3572 : Forces 14 118 8 [1,4,0,3,0,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step8656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8657⟩, True.intro⟩, step8658⟩, step8659⟩, step8660⟩, True.intro⟩, step8661⟩, step8662⟩, True.intro⟩, step8663⟩, True.intro⟩
  decide +kernel

theorem step3573 : Forces 14 118 8 [1,4,0,3,0,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(294,p 0x366b166cd524baa9a2394834518828c2),(294,p 0x366b166cd524ba69a239482c518828c2),(294,p 0x366b166cd524ba699e39482c518828c2),(294,p 0x366b165ca5249a679a314824418820c2),(883,p 0xd63089e318c)] ?_
  decide +kernel

theorem step3574 : Forces 14 118 8 [1,4,0,3,0,0,0,0,0,7,6,0,2] [] Required := by
  refine priced 10004 [(439,p 0x366b16358a36daa9a2414834518828c2),(87,p 0x366b16358a2eaa289e31482c518828c2),(88,p 0x366b16358a2eaa289e31482c418820c2),(614,p 0x366b16358a2eaa289e314824418820c2),(88,p 0x366b16358a2e9a279a314824418820c2),(88,p 0x1b358b2279a294a)] ?_
  decide +kernel

end Pure14L118
