import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25876 : Forces 14 118 11 [1,6,0,9,0,8,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25877 : Forces 14 118 11 [1,6,10,9,0,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25878 : Forces 14 118 11 [1,6,0,9,10,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step25879 : Forces 14 118 11 [1,6,0,9,0,8,10,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step47904 : Forces 14 118 12 [1,6,0,9,0,8,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step47905 : Forces 14 118 12 [1,6,11,9,0,8,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step47906 : Forces 14 118 12 [1,6,0,9,11,8,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step47907 : Forces 14 118 12 [1,6,0,9,0,8,11,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47908 : Forces 14 118 12 [1,6,0,9,0,8,0,4,10,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step86235 : Forces 14 118 13 [1,6,0,9,0,8,0,4,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86236 : Forces 14 118 13 [1,6,12,9,0,8,0,4,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step86237 : Forces 14 118 13 [1,6,0,9,12,8,0,4,10,0,11,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86238 : Forces 14 118 13 [1,6,0,9,0,8,12,4,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step86239 : Forces 14 118 13 [1,6,0,9,0,8,0,4,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step47909 : Forces 14 118 12 [1,6,0,9,0,8,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step86235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86236⟩, True.intro⟩, step86237⟩, True.intro⟩, step86238⟩, True.intro⟩, True.intro⟩, step86239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25880 : Forces 14 118 11 [1,6,0,9,0,8,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47905⟩, True.intro⟩, step47906⟩, True.intro⟩, step47907⟩, True.intro⟩, True.intro⟩, step47908⟩, step47909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25881 : Forces 14 118 11 [1,6,0,9,0,8,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step47910 : Forces 14 118 12 [1,6,0,9,0,8,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step47911 : Forces 14 118 12 [1,6,11,9,0,8,0,4,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step132633 : Forces 14 118 14 [1,6,0,9,11,8,0,4,0,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132634 : Forces 14 118 14 [1,6,13,9,11,8,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step160549 : Forces 14 118 15 [1,6,0,9,11,8,13,4,0,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160550 : Forces 14 118 15 [1,6,14,9,11,8,13,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step160551 : Forces 14 118 15 [1,6,0,9,11,8,13,4,14,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step160552 : Forces 14 118 15 [1,6,0,9,11,8,13,4,0,14,10,2,3] [] Required := by
  refine priced 10002 [(294,p 0x1b35281493894984a4a34518828c2),(1177,p 0x54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step132635 : Forces 14 118 14 [1,6,0,9,11,8,13,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step160549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160551⟩, step160552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132636 : Forces 14 118 14 [1,6,0,9,11,8,0,4,13,0,10,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step132637 : Forces 14 118 14 [1,6,0,9,11,8,0,4,0,13,10,2,3] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step86240 : Forces 14 118 13 [1,6,0,9,11,8,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step132633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132635⟩, True.intro⟩, step132636⟩, step132637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47912 : Forces 14 118 12 [1,6,0,9,11,8,0,4,0,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86240
  decide +kernel

theorem step47913 : Forces 14 118 12 [1,6,0,9,0,8,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47914 : Forces 14 118 12 [1,6,0,9,0,8,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step47915 : Forces 14 118 12 [1,6,0,9,0,8,0,4,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step25882 : Forces 14 118 11 [1,6,0,9,0,8,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step47910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47911⟩, True.intro⟩, step47912⟩, True.intro⟩, step47913⟩, True.intro⟩, step47914⟩, step47915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13508 : Forces 14 118 10 [1,6,0,9,0,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25877⟩, True.intro⟩, step25878⟩, True.intro⟩, step25879⟩, True.intro⟩, step25880⟩, step25881⟩, step25882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25883 : Forces 14 118 11 [1,6,0,0,9,8,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step25884 : Forces 14 118 11 [1,6,10,0,9,8,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step25885 : Forces 14 118 11 [1,6,0,10,9,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step25886 : Forces 14 118 11 [1,6,0,0,9,8,10,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step25887 : Forces 14 118 11 [1,6,0,0,9,8,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step47916 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step47917 : Forces 14 118 12 [1,6,11,0,9,8,0,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step47918 : Forces 14 118 12 [1,6,0,11,9,8,0,4,0,10,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x366ad46cd4a0a92730939441c834618830c2),(182,p 0x366ad46cd4a0a92730839441c834618830c2),(181,p 0x366ad46cd4a0a92730839441c834518828c2),(546,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step47919 : Forces 14 118 12 [1,6,0,0,9,8,11,4,0,10,0,2,3] [] Required := by
  refine priced 9998 [(112,p 0x366ad46cc4a0524e292612929134518828c2),(562,p 0x1b356a2a5250292712930d2c418820c2),(674,p 0xd9ab515292812938d24418820c2),(225,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step47920 : Forces 14 118 12 [1,6,0,0,9,8,0,4,11,10,0,2,3] [] Required := by
  refine priced 9997 [(625,p 0x366ad435691ab41528e612729134518828c2),(208,p 0x366ad435691ab41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step47921 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,10,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step25888 : Forces 14 118 11 [1,6,0,0,9,8,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47917⟩, step47918⟩, True.intro⟩, True.intro⟩, step47919⟩, True.intro⟩, step47920⟩, True.intro⟩, step47921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47922 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step47923 : Forces 14 118 12 [1,6,11,0,9,8,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step132638 : Forces 14 118 14 [1,6,0,11,9,8,0,4,0,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132639 : Forces 14 118 14 [1,6,13,11,9,8,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step132640 : Forces 14 118 14 [1,6,0,11,9,8,13,4,0,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step132641 : Forces 14 118 14 [1,6,0,11,9,8,0,4,13,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132642 : Forces 14 118 14 [1,6,0,11,9,8,0,4,0,13,10,2,3] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step86241 : Forces 14 118 13 [1,6,0,11,9,8,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step132638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132640⟩, True.intro⟩, step132641⟩, step132642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47924 : Forces 14 118 12 [1,6,0,11,9,8,0,4,0,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86241
  decide +kernel

theorem step47925 : Forces 14 118 12 [1,6,0,0,9,8,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47926 : Forces 14 118 12 [1,6,0,0,9,8,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step47927 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,11,10,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step25889 : Forces 14 118 11 [1,6,0,0,9,8,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step47922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47923⟩, step47924⟩, True.intro⟩, True.intro⟩, step47925⟩, True.intro⟩, step47926⟩, step47927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13509 : Forces 14 118 10 [1,6,0,0,9,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25884⟩, step25885⟩, True.intro⟩, True.intro⟩, step25886⟩, True.intro⟩, step25887⟩, step25888⟩, step25889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13510 : Forces 14 118 10 [1,6,0,0,0,8,9,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25890 : Forces 14 118 11 [1,6,0,0,0,8,0,4,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step47928 : Forces 14 118 12 [1,6,10,0,0,8,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step86242 : Forces 14 118 13 [1,6,10,11,0,8,0,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86243 : Forces 14 118 13 [1,6,10,11,12,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48d520a92730939441c8),(166,p 0x1b6ca52452904c939841ca),(334,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step86244 : Forces 14 118 13 [1,6,10,11,0,8,12,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86245 : Forces 14 118 13 [1,6,10,11,0,8,0,4,9,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step86246 : Forces 14 118 13 [1,6,10,11,0,8,0,4,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47929 : Forces 14 118 12 [1,6,10,11,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86243⟩, True.intro⟩, step86244⟩, True.intro⟩, True.intro⟩, step86245⟩, step86246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47930 : Forces 14 118 12 [1,6,10,0,11,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(333,p 0x3652944473982108),(333,p 0xd94a50739c2108)] ?_
  decide +kernel

theorem step47931 : Forces 14 118 12 [1,6,10,0,0,8,11,4,9,0,0,2,3] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48c520528e29462678e41862083102),(357,p 0xdb2529229481e68841842082102),(1429,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step47932 : Forces 14 118 12 [1,6,10,0,0,8,0,4,9,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step47933 : Forces 14 118 12 [1,6,10,0,0,8,0,4,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25891 : Forces 14 118 11 [1,6,10,0,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47929⟩, step47930⟩, True.intro⟩, step47931⟩, True.intro⟩, True.intro⟩, step47932⟩, step47933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47934 : Forces 14 118 12 [1,6,0,10,0,8,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86247 : Forces 14 118 13 [1,6,11,10,0,8,0,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86248 : Forces 14 118 13 [1,6,11,10,12,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48d520a92730939441c8),(166,p 0x1b6ca52452904c939841ca),(334,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step86249 : Forces 14 118 13 [1,6,11,10,0,8,12,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step86250 : Forces 14 118 13 [1,6,11,10,0,8,0,4,9,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step86251 : Forces 14 118 13 [1,6,11,10,0,8,0,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47935 : Forces 14 118 12 [1,6,11,10,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86248⟩, True.intro⟩, step86249⟩, True.intro⟩, True.intro⟩, step86250⟩, step86251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47936 : Forces 14 118 12 [1,6,0,10,11,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step47937 : Forces 14 118 12 [1,6,0,10,0,8,11,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47938 : Forces 14 118 12 [1,6,0,10,0,8,0,4,9,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step47939 : Forces 14 118 12 [1,6,0,10,0,8,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step25892 : Forces 14 118 11 [1,6,0,10,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47935⟩, True.intro⟩, step47936⟩, True.intro⟩, step47937⟩, True.intro⟩, True.intro⟩, step47938⟩, step47939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25893 : Forces 14 118 11 [1,6,0,0,10,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25894 : Forces 14 118 11 [1,6,0,0,0,8,10,4,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25895 : Forces 14 118 11 [1,6,0,0,0,8,0,4,9,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25896 : Forces 14 118 11 [1,6,0,0,0,8,0,4,9,0,10,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a49cc44d2c418820c2),(3077,p 0x739c59218c6),(1539,p 0x59218c6)] ?_
  decide +kernel

theorem step13511 : Forces 14 118 10 [1,6,0,0,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25891⟩, step25892⟩, step25893⟩, True.intro⟩, step25894⟩, True.intro⟩, True.intro⟩, step25895⟩, step25896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25897 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step47940 : Forces 14 118 12 [1,6,10,0,0,8,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47941 : Forces 14 118 12 [1,6,10,11,0,8,0,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step86252 : Forces 14 118 13 [1,6,10,0,11,8,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86253 : Forces 14 118 13 [1,6,10,12,11,8,0,4,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86254 : Forces 14 118 13 [1,6,10,0,11,8,12,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86255 : Forces 14 118 13 [1,6,10,0,11,8,0,4,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86256 : Forces 14 118 13 [1,6,10,0,11,8,0,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47942 : Forces 14 118 12 [1,6,10,0,11,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86253⟩, True.intro⟩, True.intro⟩, step86254⟩, True.intro⟩, step86255⟩, True.intro⟩, step86256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47943 : Forces 14 118 12 [1,6,10,0,0,8,11,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step47944 : Forces 14 118 12 [1,6,10,0,0,8,0,4,11,9,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step47945 : Forces 14 118 12 [1,6,10,0,0,8,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25898 : Forces 14 118 11 [1,6,10,0,0,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47941⟩, step47942⟩, True.intro⟩, step47943⟩, True.intro⟩, step47944⟩, True.intro⟩, step47945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25899 : Forces 14 118 11 [1,6,0,10,0,8,0,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step47946 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step47947 : Forces 14 118 12 [1,6,11,0,10,8,0,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step47948 : Forces 14 118 12 [1,6,0,11,10,8,0,4,0,9,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x366ad46cd4a0a92730939441c834618830c2),(182,p 0x366ad46cd4a0a92730839441c834618830c2),(181,p 0x366ad46cd4a0a92730839441c834518828c2),(546,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step47949 : Forces 14 118 12 [1,6,0,0,10,8,11,4,0,9,0,2,3] [] Required := by
  refine priced 9998 [(112,p 0x366ad46cc4a0524e292612929134518828c2),(562,p 0x1b356a2a5250292712930d2c418820c2),(674,p 0xd9ab515292812938d24418820c2),(225,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step47950 : Forces 14 118 12 [1,6,0,0,10,8,0,4,11,9,0,2,3] [] Required := by
  refine priced 9997 [(625,p 0x366ad435691ab41528e612729134518828c2),(208,p 0x366ad435691ab41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step47951 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,9,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step25900 : Forces 14 118 11 [1,6,0,0,10,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47947⟩, step47948⟩, True.intro⟩, True.intro⟩, step47949⟩, True.intro⟩, step47950⟩, True.intro⟩, step47951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25901 : Forces 14 118 11 [1,6,0,0,0,8,10,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step25902 : Forces 14 118 11 [1,6,0,0,0,8,0,4,10,9,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25903 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,9,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13512 : Forces 14 118 10 [1,6,0,0,0,8,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25898⟩, step25899⟩, step25900⟩, True.intro⟩, step25901⟩, True.intro⟩, step25902⟩, True.intro⟩, step25903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25904 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step25905 : Forces 14 118 11 [1,6,10,0,0,8,0,4,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1154,p 0x36a94941120e61a68841842082102),(1538,p 0x2a99294111ce61a2108),(770,p 0xaa64a501ce71a2108),(769,p 0x152529162108)] ?_
  decide +kernel

theorem step86257 : Forces 14 118 13 [1,6,0,10,0,8,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step86258 : Forces 14 118 13 [1,6,12,10,0,8,0,4,0,0,9,2,3] [] Required := by
  refine priced 11 [(2,p 0x36a92941120e61a3148),(1,p 0xaa64a50447398314a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step132643 : Forces 14 118 14 [1,6,0,10,12,8,0,4,0,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132644 : Forces 14 118 14 [1,6,13,10,12,8,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step173663 : Forces 14 118 16 [1,6,0,10,12,8,13,4,0,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step173664 : Forces 14 118 16 [1,6,15,10,12,8,13,4,0,0,9,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step180683 : Forces 14 118 17 [1,6,0,10,12,8,13,4,15,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180684 : Forces 14 118 17 [1,6,16,10,12,8,13,4,15,0,9,2,3] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step180685 : Forces 14 118 17 [1,6,0,10,12,8,13,4,15,16,9,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step173665 : Forces 14 118 16 [1,6,0,10,12,8,13,4,15,0,9,2,3] [] Required := by
  refine splitGap ?_ step180683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180686 : Forces 14 118 17 [1,6,0,10,12,8,13,4,0,15,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step180687 : Forces 14 118 17 [1,6,16,10,12,8,13,4,0,15,9,2,3] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step180688 : Forces 14 118 17 [1,6,0,10,12,8,13,4,16,15,9,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step173666 : Forces 14 118 16 [1,6,0,10,12,8,13,4,0,15,9,2,3] [] Required := by
  refine splitGap ?_ step180686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160553 : Forces 14 118 15 [1,6,0,10,12,8,13,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step173663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173665⟩, step173666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132645 : Forces 14 118 14 [1,6,0,10,12,8,13,4,0,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160553
  decide +kernel

theorem step173667 : Forces 14 118 16 [1,6,0,10,12,8,0,4,13,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173668 : Forces 14 118 16 [1,6,15,10,12,8,0,4,13,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step180689 : Forces 14 118 17 [1,6,0,10,12,8,15,4,13,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180690 : Forces 14 118 17 [1,6,16,10,12,8,15,4,13,0,9,2,3] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step180691 : Forces 14 118 17 [1,6,0,10,12,8,15,4,13,16,9,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step173669 : Forces 14 118 16 [1,6,0,10,12,8,15,4,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step180689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173670 : Forces 14 118 16 [1,6,0,10,12,8,0,4,13,15,9,2,3] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step160554 : Forces 14 118 15 [1,6,0,10,12,8,0,4,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step173667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173669⟩, True.intro⟩, True.intro⟩, step173670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132646 : Forces 14 118 14 [1,6,0,10,12,8,0,4,13,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160554
  decide +kernel

theorem step132647 : Forces 14 118 14 [1,6,0,10,12,8,0,4,0,13,9,2,3] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step86259 : Forces 14 118 13 [1,6,0,10,12,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step132643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132645⟩, True.intro⟩, step132646⟩, step132647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86260 : Forces 14 118 13 [1,6,0,10,0,8,12,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(1428,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step86261 : Forces 14 118 13 [1,6,0,10,0,8,0,4,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step86262 : Forces 14 118 13 [1,6,0,10,0,8,0,4,0,12,9,2,3] [] Required := by
  refine priced 20 [(1,p 0xb94941320e61e314824418820c2),(1,p 0xa94941320e61a314824418820c2),(1,p 0xa94941320e61a314824318818c2),(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step47952 : Forces 14 118 12 [1,6,0,10,0,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86258⟩, True.intro⟩, step86259⟩, True.intro⟩, step86260⟩, True.intro⟩, step86261⟩, step86262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25906 : Forces 14 118 11 [1,6,0,10,0,8,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47952
  decide +kernel

theorem step86263 : Forces 14 118 13 [1,6,0,0,10,8,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step86264 : Forces 14 118 13 [1,6,12,0,10,8,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step132648 : Forces 14 118 14 [1,6,0,12,10,8,0,4,0,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132649 : Forces 14 118 14 [1,6,13,12,10,8,0,4,0,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0x65325282239cc),(1,p 0x154c94a041ce),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step132650 : Forces 14 118 14 [1,6,0,12,10,8,13,4,0,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xca64a501c318818c2),(1,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step132651 : Forces 14 118 14 [1,6,0,12,10,8,0,4,13,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step132652 : Forces 14 118 14 [1,6,0,12,10,8,0,4,0,13,9,2,3] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step86265 : Forces 14 118 13 [1,6,0,12,10,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step132648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132650⟩, True.intro⟩, step132651⟩, step132652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86266 : Forces 14 118 13 [1,6,0,0,10,8,12,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d5292812938d24418820c2),(1428,p 0x55325281218c6)] ?_
  decide +kernel

theorem step86267 : Forces 14 118 13 [1,6,0,0,10,8,0,4,12,0,9,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa41324e610728d34518828c2),(1,p 0x294a10738b1c318818c2),(3,p 0x529420e71218c6)] ?_
  decide +kernel

theorem step86268 : Forces 14 118 13 [1,6,0,0,10,8,0,4,0,12,9,2,3] [] Required := by
  refine priced 9999 [(357,p 0xd9a941524e612729134518828c2),(714,p 0x5494a0890730b1c318818c2),(1429,p 0x13252810738b1c318818c2)] ?_
  decide +kernel

theorem step47953 : Forces 14 118 12 [1,6,0,0,10,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86264⟩, step86265⟩, True.intro⟩, True.intro⟩, step86266⟩, True.intro⟩, step86267⟩, step86268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25907 : Forces 14 118 11 [1,6,0,0,10,8,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47953
  decide +kernel

theorem step25908 : Forces 14 118 11 [1,6,0,0,0,8,10,4,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step25909 : Forces 14 118 11 [1,6,0,0,0,8,0,4,10,0,9,2,3] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step25910 : Forces 14 118 11 [1,6,0,0,0,8,0,4,0,10,9,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13513 : Forces 14 118 10 [1,6,0,0,0,8,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25905⟩, step25906⟩, step25907⟩, True.intro⟩, step25908⟩, True.intro⟩, step25909⟩, step25910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
