import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19255 : Forces 14 118 10 [1,4,0,0,0,0,0,7,3,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step19256 : Forces 14 118 10 [1,4,9,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine priced 9996 [(571,p 0xdb66a9235482eaa678c41862083102),(286,p 0xdae529229482679a58841842082102),(143,p 0x6d52949266962108),(1000,p 0x2d6b1e6962108)] ?_
  decide +kernel

theorem step68963 : Forces 14 118 12 [1,4,0,9,0,0,0,7,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step68964 : Forces 14 118 12 [1,4,11,9,0,0,0,7,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db2d4914a4134cd18a40a51852882942),(1,p 0xdaa529229482679a2948)] ?_
  decide +kernel

theorem step68965 : Forces 14 118 12 [1,4,0,9,11,0,0,7,3,0,0,6,2] [] Required := by
  refine priced 10000 [(154,p 0x6db35491aa4154c9314418834618830c2),(615,p 0x6db354918a4154c9314398834518828c2),(308,p 0x1b54a52499e318a24418820c2),(154,p 0x5ad63c631818c6)] ?_
  decide +kernel

theorem step115345 : Forces 14 118 13 [1,4,0,9,0,11,0,7,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115346 : Forces 14 118 13 [1,4,12,9,0,11,0,7,3,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48b520a92730f18a40a51852882942),(3,p 0x6d5294914a4131ce61a2948)] ?_
  decide +kernel

theorem step115347 : Forces 14 118 13 [1,4,0,9,12,11,0,7,3,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step115348 : Forces 14 118 13 [1,4,0,9,0,11,12,7,3,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9aa48d5205a8e294626414834618830c2),(555,p 0xdaa529229481a294824418820c2)] ?_
  decide +kernel

theorem step115349 : Forces 14 118 13 [1,4,0,9,0,11,0,7,3,12,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e626394834518828c2)] ?_
  decide +kernel

theorem step151424 : Forces 14 118 14 [1,4,0,9,0,11,0,7,3,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151425 : Forces 14 118 14 [1,4,13,9,0,11,0,7,3,0,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step168872 : Forces 14 118 15 [1,4,0,9,13,11,0,7,3,0,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168873 : Forces 14 118 15 [1,4,14,9,13,11,0,7,3,0,12,6,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step168874 : Forces 14 118 15 [1,4,0,9,13,11,14,7,3,0,12,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step168875 : Forces 14 118 15 [1,4,0,9,13,11,0,7,3,14,12,6,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step151426 : Forces 14 118 14 [1,4,0,9,13,11,0,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step168872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168874⟩, True.intro⟩, True.intro⟩, step168875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151427 : Forces 14 118 14 [1,4,0,9,0,11,13,7,3,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step151428 : Forces 14 118 14 [1,4,0,9,0,11,0,7,3,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115350 : Forces 14 118 13 [1,4,0,9,0,11,0,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step151424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151425⟩, True.intro⟩, step151426⟩, True.intro⟩, step151427⟩, True.intro⟩, True.intro⟩, step151428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68966 : Forces 14 118 12 [1,4,0,9,0,11,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115346⟩, True.intro⟩, step115347⟩, True.intro⟩, step115348⟩, True.intro⟩, True.intro⟩, step115349⟩, step115350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115351 : Forces 14 118 13 [1,4,0,9,0,0,11,7,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step115352 : Forces 14 118 13 [1,4,12,9,0,0,11,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step115353 : Forces 14 118 13 [1,4,0,9,12,0,11,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step115354 : Forces 14 118 13 [1,4,0,9,0,12,11,7,3,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9aa48d5205a8e294626414834618830c2),(555,p 0xdaa529229481a294824418820c2)] ?_
  decide +kernel

theorem step115355 : Forces 14 118 13 [1,4,0,9,0,0,11,7,3,12,0,6,2] [] Required := by
  refine priced 9999 [(76,p 0x1b356a1ab48c5a09a6394834618830c2),(382,p 0x1b356a1ab48b5a09a6394834518828c2),(76,p 0xd9ab50d5a499e394834518828c2),(229,p 0xd9ab50d5a499e31482c418820c2),(153,p 0xd9ab50c5a499e31482c418820c2),(382,p 0xd5ac79a294824318818c2),(76,p 0x356b1e314a24318818c2),(76,p 0x318c)] ?_
  decide +kernel

theorem step115356 : Forces 14 118 13 [1,4,0,9,0,0,11,7,3,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step68967 : Forces 14 118 12 [1,4,0,9,0,0,11,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115352⟩, True.intro⟩, step115353⟩, step115354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115355⟩, step115356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68968 : Forces 14 118 12 [1,4,0,9,0,0,0,7,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x6cd5a86ad235682aaa2394834518828c2),(555,p 0x6cd5a86ad22d682a9a2394834518828c2),(159,p 0x6cd5a86ad22d682a9a231482c518828c2),(79,p 0x1b2d6a2a89a294824418820c2),(159,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step115357 : Forces 14 118 13 [1,4,0,9,0,0,0,7,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step115358 : Forces 14 118 13 [1,4,12,9,0,0,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step115359 : Forces 14 118 13 [1,4,0,9,12,0,0,7,3,0,11,6,2] [] Required := by
  refine priced 10004 [(122,p 0x1b35491aa4154c9314398834618830c2),(610,p 0x1b35491aa4154c9314398834518828c2),(244,p 0x54a52499e318a24418820c2),(975,p 0x3c631818c6)] ?_
  decide +kernel

theorem step151429 : Forces 14 118 14 [1,4,0,9,0,12,0,7,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151430 : Forces 14 118 14 [1,4,13,9,0,12,0,7,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168876 : Forces 14 118 15 [1,4,0,9,13,12,0,7,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168877 : Forces 14 118 15 [1,4,14,9,13,12,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168878 : Forces 14 118 15 [1,4,0,9,13,12,14,7,3,0,11,6,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520528e34518828c2)] ?_
  decide +kernel

theorem step168879 : Forces 14 118 15 [1,4,0,9,13,12,0,7,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151431 : Forces 14 118 14 [1,4,0,9,13,12,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168878⟩, True.intro⟩, True.intro⟩, step168879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168880 : Forces 14 118 15 [1,4,0,9,0,12,13,7,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168881 : Forces 14 118 15 [1,4,14,9,0,12,13,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168882 : Forces 14 118 15 [1,4,0,9,14,12,13,7,3,0,11,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step168883 : Forces 14 118 15 [1,4,0,9,0,12,13,7,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151432 : Forces 14 118 14 [1,4,0,9,0,12,13,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168881⟩, True.intro⟩, step168882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151433 : Forces 14 118 14 [1,4,0,9,0,12,0,7,3,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115360 : Forces 14 118 13 [1,4,0,9,0,12,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151430⟩, True.intro⟩, step151431⟩, True.intro⟩, step151432⟩, True.intro⟩, True.intro⟩, step151433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115361 : Forces 14 118 13 [1,4,0,9,0,0,12,7,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115362 : Forces 14 118 13 [1,4,0,9,0,0,0,7,3,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step68969 : Forces 14 118 12 [1,4,0,9,0,0,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115358⟩, True.intro⟩, step115359⟩, step115360⟩, step115361⟩, True.intro⟩, True.intro⟩, step115362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36370 : Forces 14 118 11 [1,4,0,9,0,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68964⟩, True.intro⟩, step68965⟩, step68966⟩, step68967⟩, True.intro⟩, True.intro⟩, step68968⟩, step68969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19257 : Forces 14 118 10 [1,4,0,9,0,0,0,7,3,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step36370
  decide +kernel

theorem step19258 : Forces 14 118 10 [1,4,0,0,9,0,0,7,3,0,0,6,2] [] Required := by
  refine priced 10003 [(345,p 0xdb66a9235482a992628f34618830c2),(345,p 0xdb66a9231482a992628f34518828c2),(344,p 0x6d529492678c628b24318818c2),(345,p 0x6d529492668c628b1c318818c2)] ?_
  decide +kernel

theorem step68970 : Forces 14 118 12 [1,4,0,0,0,9,0,7,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step115363 : Forces 14 118 13 [1,4,11,0,0,9,0,7,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step115364 : Forces 14 118 13 [1,4,11,12,0,9,0,7,3,0,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x36d9aa48d520a9473131ca40c51862883142),(1,p 0x6d5294914a41320e61a2948)] ?_
  decide +kernel

theorem step115365 : Forces 14 118 13 [1,4,11,0,12,9,0,7,3,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939478c41862083102),(222,p 0x1b54a52452904c73982108),(1111,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step115366 : Forces 14 118 13 [1,4,11,0,0,9,12,7,3,0,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xdaa529229481a58841842082102),(1666,p 0xdaa529229481a2108)] ?_
  decide +kernel

theorem step115367 : Forces 14 118 13 [1,4,11,0,0,9,0,7,3,12,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115368 : Forces 14 118 13 [1,4,11,0,0,9,0,7,3,0,12,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa41524e62668c41852082902),(333,p 0x17294914a41320e61a58841842082102),(1667,p 0x1ce7162108)] ?_
  decide +kernel

theorem step68971 : Forces 14 118 12 [1,4,11,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115364⟩, step115365⟩, True.intro⟩, step115366⟩, True.intro⟩, True.intro⟩, step115367⟩, step115368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115369 : Forces 14 118 13 [1,4,0,11,0,9,0,7,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115370 : Forces 14 118 13 [1,4,12,11,0,9,0,7,3,0,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x36d9aa48d520a9473131ca40c51862883142),(1,p 0x6d5294914a41320e61a2948)] ?_
  decide +kernel

theorem step115371 : Forces 14 118 13 [1,4,0,11,12,9,0,7,3,0,0,6,2] [] Required := by
  refine priced 14 [(1,p 0x36d9aa48d520a94730939449c834618830c2)] ?_
  decide +kernel

theorem step115372 : Forces 14 118 13 [1,4,0,11,0,9,12,7,3,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9aa48d5205a8e294626414834618830c2),(555,p 0xdaa529229481a294824418820c2)] ?_
  decide +kernel

theorem step115373 : Forces 14 118 13 [1,4,0,11,0,9,0,7,3,12,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e626394834518828c2)] ?_
  decide +kernel

theorem step151434 : Forces 14 118 14 [1,4,0,11,0,9,0,7,3,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151435 : Forces 14 118 14 [1,4,13,11,0,9,0,7,3,0,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step151436 : Forces 14 118 14 [1,4,0,11,13,9,0,7,3,0,12,6,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step151437 : Forces 14 118 14 [1,4,0,11,0,9,13,7,3,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step151438 : Forces 14 118 14 [1,4,0,11,0,9,0,7,3,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115374 : Forces 14 118 13 [1,4,0,11,0,9,0,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step151434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151435⟩, True.intro⟩, step151436⟩, True.intro⟩, step151437⟩, True.intro⟩, True.intro⟩, step151438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68972 : Forces 14 118 12 [1,4,0,11,0,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115370⟩, True.intro⟩, step115371⟩, True.intro⟩, step115372⟩, True.intro⟩, True.intro⟩, step115373⟩, step115374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68973 : Forces 14 118 12 [1,4,0,0,11,9,0,7,3,0,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0x6db35491aa41528e612728f34618830c2),(227,p 0x1b54a52498e73091c318818c2),(909,p 0x5ad61ce71218c6),(227,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step68974 : Forces 14 118 12 [1,4,0,0,0,9,11,7,3,0,0,6,2] [] Required := by
  refine priced 10000 [(429,p 0x6db35491aa40b51c528c4d134618830c2),(142,p 0x6db35491aa40a51c528c4cf34518828c2),(429,p 0x1b54a524529034b24418820c2),(286,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step68975 : Forces 14 118 12 [1,4,0,0,0,9,0,7,3,11,0,6,2] [] Required := by
  refine priced 9998 [(323,p 0x6cd5a86ad235682e51cc55334618830c2),(483,p 0x6cd5a86ad235682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step115375 : Forces 14 118 13 [1,4,0,0,0,9,0,7,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step115376 : Forces 14 118 13 [1,4,12,0,0,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step151439 : Forces 14 118 14 [1,4,0,12,0,9,0,7,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151440 : Forces 14 118 14 [1,4,13,12,0,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168884 : Forces 14 118 15 [1,4,0,12,13,9,0,7,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168885 : Forces 14 118 15 [1,4,14,12,13,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168886 : Forces 14 118 15 [1,4,0,12,13,9,14,7,3,0,11,6,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520528e34518828c2)] ?_
  decide +kernel

theorem step168887 : Forces 14 118 15 [1,4,0,12,13,9,0,7,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151441 : Forces 14 118 14 [1,4,0,12,13,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168886⟩, True.intro⟩, True.intro⟩, step168887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168888 : Forces 14 118 15 [1,4,0,12,0,9,13,7,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168889 : Forces 14 118 15 [1,4,14,12,0,9,13,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168890 : Forces 14 118 15 [1,4,0,12,14,9,13,7,3,0,11,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step168891 : Forces 14 118 15 [1,4,0,12,0,9,13,7,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151442 : Forces 14 118 14 [1,4,0,12,0,9,13,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168889⟩, True.intro⟩, step168890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151443 : Forces 14 118 14 [1,4,0,12,0,9,0,7,3,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115377 : Forces 14 118 13 [1,4,0,12,0,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151440⟩, True.intro⟩, step151441⟩, True.intro⟩, step151442⟩, True.intro⟩, True.intro⟩, step151443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151444 : Forces 14 118 14 [1,4,0,0,12,9,0,7,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step151445 : Forces 14 118 14 [1,4,13,0,12,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step151446 : Forces 14 118 14 [1,4,0,13,12,9,0,7,3,0,11,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step151447 : Forces 14 118 14 [1,4,0,0,12,9,13,7,3,0,11,6,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5246a902d4714a30f34518828c2),(5,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step151448 : Forces 14 118 14 [1,4,0,0,12,9,0,7,3,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step115378 : Forces 14 118 13 [1,4,0,0,12,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151445⟩, step151446⟩, True.intro⟩, True.intro⟩, step151447⟩, True.intro⟩, True.intro⟩, step151448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115379 : Forces 14 118 13 [1,4,0,0,0,9,12,7,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115380 : Forces 14 118 13 [1,4,0,0,0,9,0,7,3,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68976 : Forces 14 118 12 [1,4,0,0,0,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115376⟩, step115377⟩, step115378⟩, True.intro⟩, step115379⟩, True.intro⟩, True.intro⟩, step115380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36371 : Forces 14 118 11 [1,4,0,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68971⟩, step68972⟩, step68973⟩, True.intro⟩, step68974⟩, True.intro⟩, True.intro⟩, step68975⟩, step68976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19259 : Forces 14 118 10 [1,4,0,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step36371
  decide +kernel

theorem step19260 : Forces 14 118 10 [1,4,0,0,0,0,9,7,3,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step19261 : Forces 14 118 10 [1,4,0,0,0,0,0,7,3,9,0,6,2] [] Required := by
  refine priced 9999 [(131,p 0xd9ab50d5a46ad05d54cf34518828c2),(196,p 0xd9ab50d5a462d055544f34518828c2),(392,p 0xd9ab50d5a45ad055344f34518828c2),(196,p 0xd9ab50d5a45ad055344d2c518828c2),(65,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step19262 : Forces 14 118 10 [1,4,0,0,0,0,0,7,3,0,9,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6cd5246a905534cf34518828c2),(715,p 0x529444d2c91c318818c2),(714,p 0x79a59218c6),(714,p 0x63182108)] ?_
  decide +kernel

theorem step10079 : Forces 14 118 9 [1,4,0,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step19255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19256⟩, step19257⟩, step19258⟩, step19259⟩, step19260⟩, True.intro⟩, True.intro⟩, step19261⟩, step19262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4289 : Forces 14 118 8 [1,4,0,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step10079
  decide +kernel

theorem step4290 : Forces 14 118 8 [1,4,0,0,0,0,0,0,3,7,0,6,2] [] Required := by
  refine priced 10000 [(64,p 0x1b356a1ab4975554cf34518828c2),(605,p 0x1b356a1ab49755344f34518828c2),(63,p 0x1b356a1ab49755344d34518828c2),(287,p 0x1b356a1ab4955533cd2c418820c2),(96,p 0x2d6b2679e294a1c318818c2),(31,p 0x2679a294a1c318818c2),(96,p 0x79a294a1c318818c2)] ?_
  decide +kernel

theorem step19263 : Forces 14 118 10 [1,4,0,0,0,0,0,0,3,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step19264 : Forces 14 118 10 [1,4,9,0,0,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step36372 : Forces 14 118 11 [1,4,0,9,0,0,0,0,3,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step36373 : Forces 14 118 11 [1,4,10,9,0,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step36374 : Forces 14 118 11 [1,4,0,9,10,0,0,0,3,0,7,6,2] [] Required := by
  refine priced 10003 [(526,p 0x366a925d34c731439882c518828c2),(527,p 0x366a925534c731439882c518828c2),(526,p 0x133c631818c6),(1053,p 0x89e318c)] ?_
  decide +kernel

theorem step68977 : Forces 14 118 12 [1,4,0,9,0,10,0,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68978 : Forces 14 118 12 [1,4,11,9,0,10,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115381 : Forces 14 118 13 [1,4,0,9,11,10,0,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115382 : Forces 14 118 13 [1,4,12,9,11,10,0,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step168892 : Forces 14 118 15 [1,4,0,9,11,10,12,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168893 : Forces 14 118 15 [1,4,14,9,11,10,12,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step183526 : Forces 14 118 17 [1,4,0,9,11,10,12,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183527 : Forces 14 118 17 [1,4,16,9,11,10,12,14,3,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step183528 : Forces 14 118 17 [1,4,0,9,11,10,12,14,3,16,7,6,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step177933 : Forces 14 118 16 [1,4,0,9,11,10,12,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168894 : Forces 14 118 15 [1,4,0,9,11,10,12,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177933
  decide +kernel

theorem step168895 : Forces 14 118 15 [1,4,0,9,11,10,12,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151449 : Forces 14 118 14 [1,4,0,9,11,10,12,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168894⟩, True.intro⟩, step168895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115383 : Forces 14 118 13 [1,4,0,9,11,10,12,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151449
  decide +kernel

theorem step115384 : Forces 14 118 13 [1,4,0,9,11,10,0,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115385 : Forces 14 118 13 [1,4,0,9,11,10,0,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68979 : Forces 14 118 12 [1,4,0,9,11,10,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115383⟩, step115384⟩, True.intro⟩, step115385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115386 : Forces 14 118 13 [1,4,0,9,0,10,11,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115387 : Forces 14 118 13 [1,4,12,9,0,10,11,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step115388 : Forces 14 118 13 [1,4,0,9,12,10,11,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115389 : Forces 14 118 13 [1,4,0,9,0,10,11,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115390 : Forces 14 118 13 [1,4,0,9,0,10,11,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68980 : Forces 14 118 12 [1,4,0,9,0,10,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115387⟩, True.intro⟩, step115388⟩, True.intro⟩, True.intro⟩, step115389⟩, True.intro⟩, step115390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68981 : Forces 14 118 12 [1,4,0,9,0,10,0,11,3,0,7,6,2] [] Required := by
  refine priced 10000 [(333,p 0x1b354916a41324e61e394834518828c2),(667,p 0x1b354916a41324e61e31482c418820c2),(2000,p 0xe738529418c6),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step68982 : Forces 14 118 12 [1,4,0,9,0,10,0,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36375 : Forces 14 118 11 [1,4,0,9,0,10,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step68977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68978⟩, True.intro⟩, step68979⟩, True.intro⟩, step68980⟩, step68981⟩, True.intro⟩, step68982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68983 : Forces 14 118 12 [1,4,0,9,0,0,10,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68984 : Forces 14 118 12 [1,4,11,9,0,0,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115391 : Forces 14 118 13 [1,4,0,9,11,0,10,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115392 : Forces 14 118 13 [1,4,12,9,11,0,10,0,3,0,7,6,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step168896 : Forces 14 118 15 [1,4,0,9,11,12,10,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168897 : Forces 14 118 15 [1,4,14,9,11,12,10,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step183529 : Forces 14 118 17 [1,4,0,9,11,12,10,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183530 : Forces 14 118 17 [1,4,16,9,11,12,10,14,3,0,7,6,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step183531 : Forces 14 118 17 [1,4,0,9,11,12,10,14,3,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step177934 : Forces 14 118 16 [1,4,0,9,11,12,10,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168898 : Forces 14 118 15 [1,4,0,9,11,12,10,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177934
  decide +kernel

theorem step168899 : Forces 14 118 15 [1,4,0,9,11,12,10,0,3,14,7,6,2] [] Required := by
  refine collision 3 6 8 13 32 ?_
  decide +kernel

theorem step151450 : Forces 14 118 14 [1,4,0,9,11,12,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168898⟩, True.intro⟩, step168899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115393 : Forces 14 118 13 [1,4,0,9,11,12,10,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151450
  decide +kernel

theorem step115394 : Forces 14 118 13 [1,4,0,9,11,0,10,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115395 : Forces 14 118 13 [1,4,0,9,11,0,10,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68985 : Forces 14 118 12 [1,4,0,9,11,0,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115392⟩, True.intro⟩, True.intro⟩, step115393⟩, True.intro⟩, step115394⟩, True.intro⟩, step115395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115396 : Forces 14 118 13 [1,4,0,9,0,11,10,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115397 : Forces 14 118 13 [1,4,12,9,0,11,10,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step115398 : Forces 14 118 13 [1,4,0,9,12,11,10,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115399 : Forces 14 118 13 [1,4,0,9,0,11,10,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115400 : Forces 14 118 13 [1,4,0,9,0,11,10,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68986 : Forces 14 118 12 [1,4,0,9,0,11,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115397⟩, True.intro⟩, step115398⟩, True.intro⟩, True.intro⟩, step115399⟩, True.intro⟩, step115400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68987 : Forces 14 118 12 [1,4,0,9,0,0,10,11,3,0,7,6,2] [] Required := by
  refine priced 40 [(2,p 0x1b35491aa40b51c9a639482c518828c2),(1,p 0xd9aa48b52099e31482c418820c2),(1,p 0x1529491e294a24318818c2),(11,p 0x34529418c6)] ?_
  decide +kernel

theorem step68988 : Forces 14 118 12 [1,4,0,9,0,0,10,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36376 : Forces 14 118 11 [1,4,0,9,0,0,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step68983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68984⟩, True.intro⟩, step68985⟩, step68986⟩, True.intro⟩, step68987⟩, True.intro⟩, step68988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36377 : Forces 14 118 11 [1,4,0,9,0,0,0,10,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36378 : Forces 14 118 11 [1,4,0,9,0,0,0,0,3,10,7,6,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19265 : Forces 14 118 10 [1,4,0,9,0,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step36372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36373⟩, True.intro⟩, step36374⟩, step36375⟩, step36376⟩, step36377⟩, True.intro⟩, step36378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
