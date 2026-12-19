import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26999 : Forces 14 118 11 [1,3,0,5,0,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step27000 : Forces 14 118 11 [1,3,10,5,0,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step27001 : Forces 14 118 11 [1,3,0,5,10,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step49828 : Forces 14 118 12 [1,3,0,5,0,10,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49829 : Forces 14 118 12 [1,3,11,5,0,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa495290712830f1ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c62902946),(834,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step49830 : Forces 14 118 12 [1,3,0,5,11,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x36d9aa4952907128308414420834618830c2),(667,p 0x36d9aa495290712830841442082c518828c2)] ?_
  decide +kernel

theorem step88090 : Forces 14 118 13 [1,3,0,5,0,10,7,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88091 : Forces 14 118 13 [1,3,12,5,0,10,7,11,9,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step88092 : Forces 14 118 13 [1,3,0,5,12,10,7,11,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step133519 : Forces 14 118 14 [1,3,0,5,0,10,7,11,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133520 : Forces 14 118 14 [1,3,13,5,0,10,7,11,9,12,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133521 : Forces 14 118 14 [1,3,0,5,13,10,7,11,9,12,0,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133522 : Forces 14 118 14 [1,3,0,5,0,10,7,11,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88093 : Forces 14 118 13 [1,3,0,5,0,10,7,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step133519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133520⟩, True.intro⟩, step133521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88094 : Forces 14 118 13 [1,3,0,5,0,10,7,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49831 : Forces 14 118 12 [1,3,0,5,0,10,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step88090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88091⟩, True.intro⟩, step88092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88093⟩, step88094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88095 : Forces 14 118 13 [1,3,0,5,0,10,7,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88096 : Forces 14 118 13 [1,3,12,5,0,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88097 : Forces 14 118 13 [1,3,0,5,12,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133523 : Forces 14 118 14 [1,3,0,5,0,10,7,12,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133524 : Forces 14 118 14 [1,3,13,5,0,10,7,12,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133525 : Forces 14 118 14 [1,3,0,5,13,10,7,12,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step133526 : Forces 14 118 14 [1,3,0,5,0,10,7,12,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step88098 : Forces 14 118 13 [1,3,0,5,0,10,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step133523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133524⟩, True.intro⟩, step133525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88099 : Forces 14 118 13 [1,3,0,5,0,10,7,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49832 : Forces 14 118 12 [1,3,0,5,0,10,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step88095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88096⟩, True.intro⟩, step88097⟩, True.intro⟩, True.intro⟩, step88098⟩, True.intro⟩, True.intro⟩, step88099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49833 : Forces 14 118 12 [1,3,0,5,0,10,7,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27002 : Forces 14 118 11 [1,3,0,5,0,10,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49829⟩, True.intro⟩, step49830⟩, True.intro⟩, True.intro⟩, step49831⟩, True.intro⟩, step49832⟩, step49833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49834 : Forces 14 118 12 [1,3,0,5,0,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49835 : Forces 14 118 12 [1,3,11,5,0,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step88100 : Forces 14 118 13 [1,3,0,5,11,0,7,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88101 : Forces 14 118 13 [1,3,12,5,11,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88102 : Forces 14 118 13 [1,3,0,5,11,12,7,10,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step88103 : Forces 14 118 13 [1,3,0,5,11,0,7,10,9,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step133527 : Forces 14 118 14 [1,3,0,5,11,0,7,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133528 : Forces 14 118 14 [1,3,13,5,11,0,7,10,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133529 : Forces 14 118 14 [1,3,0,5,11,13,7,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step133530 : Forces 14 118 14 [1,3,0,5,11,0,7,10,9,13,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2)] ?_
  decide +kernel

theorem step88104 : Forces 14 118 13 [1,3,0,5,11,0,7,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step133527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133528⟩, True.intro⟩, True.intro⟩, step133529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49836 : Forces 14 118 12 [1,3,0,5,11,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step88100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88101⟩, True.intro⟩, True.intro⟩, step88102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88103⟩, step88104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88105 : Forces 14 118 13 [1,3,0,5,0,11,7,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88106 : Forces 14 118 13 [1,3,12,5,0,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88107 : Forces 14 118 13 [1,3,0,5,12,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133531 : Forces 14 118 14 [1,3,0,5,0,11,7,10,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133532 : Forces 14 118 14 [1,3,13,5,0,11,7,10,9,12,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133533 : Forces 14 118 14 [1,3,0,5,13,11,7,10,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133534 : Forces 14 118 14 [1,3,0,5,0,11,7,10,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88108 : Forces 14 118 13 [1,3,0,5,0,11,7,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step133531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133532⟩, True.intro⟩, step133533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88109 : Forces 14 118 13 [1,3,0,5,0,11,7,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49837 : Forces 14 118 12 [1,3,0,5,0,11,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step88105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88106⟩, True.intro⟩, step88107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88108⟩, step88109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88110 : Forces 14 118 13 [1,3,0,5,0,0,7,10,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88111 : Forces 14 118 13 [1,3,12,5,0,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88112 : Forces 14 118 13 [1,3,0,5,12,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88113 : Forces 14 118 13 [1,3,0,5,0,12,7,10,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step88114 : Forces 14 118 13 [1,3,0,5,0,0,7,10,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49838 : Forces 14 118 12 [1,3,0,5,0,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step88110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88111⟩, True.intro⟩, step88112⟩, step88113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49839 : Forces 14 118 12 [1,3,0,5,0,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step27003 : Forces 14 118 11 [1,3,0,5,0,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49835⟩, True.intro⟩, step49836⟩, step49837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49838⟩, step49839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27004 : Forces 14 118 11 [1,3,0,5,0,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad25ca41c99e39482c518828c2),(555,p 0x6cd5a862d254a41c99e39482c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step49840 : Forces 14 118 12 [1,3,0,5,0,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49841 : Forces 14 118 12 [1,3,11,5,0,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49842 : Forces 14 118 12 [1,3,0,5,11,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step49843 : Forces 14 118 12 [1,3,0,5,0,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step49844 : Forces 14 118 12 [1,3,0,5,0,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step49845 : Forces 14 118 12 [1,3,0,5,0,0,7,0,9,11,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x5ca41c9a2394834518828c2),(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step27005 : Forces 14 118 11 [1,3,0,5,0,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step49840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49841⟩, True.intro⟩, step49842⟩, step49843⟩, True.intro⟩, step49844⟩, True.intro⟩, step49845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14087 : Forces 14 118 10 [1,3,0,5,0,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step26999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27000⟩, True.intro⟩, step27001⟩, step27002⟩, True.intro⟩, step27003⟩, True.intro⟩, step27004⟩, step27005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27006 : Forces 14 118 11 [1,3,0,5,0,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step27007 : Forces 14 118 11 [1,3,10,5,0,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xd96b51344841c7962948),(1666,p 0x16b59344841c7962948),(1667,p 0x16b59344841c6962948)] ?_
  decide +kernel

theorem step27008 : Forces 14 118 11 [1,3,0,5,10,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step49846 : Forces 14 118 12 [1,3,0,5,0,10,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49847 : Forces 14 118 12 [1,3,11,5,0,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8aa6420e21061a3148)] ?_
  decide +kernel

theorem step49848 : Forces 14 118 12 [1,3,0,5,11,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d5290712830841442082c518828c2),(1,p 0xd9ab51754941c420c2c418820c2)] ?_
  decide +kernel

theorem step88115 : Forces 14 118 13 [1,3,0,5,0,10,7,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88116 : Forces 14 118 13 [1,3,12,5,0,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step88117 : Forces 14 118 13 [1,3,0,5,12,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133535 : Forces 14 118 14 [1,3,0,5,0,10,7,11,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133536 : Forces 14 118 14 [1,3,13,5,0,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133537 : Forces 14 118 14 [1,3,0,5,13,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step133538 : Forces 14 118 14 [1,3,0,5,0,10,7,11,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88118 : Forces 14 118 13 [1,3,0,5,0,10,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step133535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133536⟩, True.intro⟩, step133537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88119 : Forces 14 118 13 [1,3,0,5,0,10,7,11,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49849 : Forces 14 118 12 [1,3,0,5,0,10,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step88115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88116⟩, True.intro⟩, step88117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88118⟩, True.intro⟩, step88119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88120 : Forces 14 118 13 [1,3,0,5,0,10,7,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88121 : Forces 14 118 13 [1,3,12,5,0,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88122 : Forces 14 118 13 [1,3,0,5,12,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133539 : Forces 14 118 14 [1,3,0,5,0,10,7,12,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133540 : Forces 14 118 14 [1,3,13,5,0,10,7,12,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step133541 : Forces 14 118 14 [1,3,0,5,13,10,7,12,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step133542 : Forces 14 118 14 [1,3,0,5,0,10,7,12,11,9,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step88123 : Forces 14 118 13 [1,3,0,5,0,10,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step133539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133540⟩, True.intro⟩, step133541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88124 : Forces 14 118 13 [1,3,0,5,0,10,7,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49850 : Forces 14 118 12 [1,3,0,5,0,10,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step88120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88121⟩, True.intro⟩, step88122⟩, True.intro⟩, True.intro⟩, step88123⟩, True.intro⟩, True.intro⟩, step88124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49851 : Forces 14 118 12 [1,3,0,5,0,10,7,0,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27009 : Forces 14 118 11 [1,3,0,5,0,10,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step49846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49847⟩, True.intro⟩, step49848⟩, True.intro⟩, True.intro⟩, step49849⟩, step49850⟩, True.intro⟩, step49851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49852 : Forces 14 118 12 [1,3,0,5,0,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49853 : Forces 14 118 12 [1,3,11,5,0,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 10001 [(588,p 0x366ad45ca4a0524e4d118a40a51852882942),(588,p 0xd98b51529281293913452902946),(589,p 0xd98b51525281293913452902946)] ?_
  decide +kernel

theorem step49854 : Forces 14 118 12 [1,3,0,5,11,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88125 : Forces 14 118 13 [1,3,0,5,0,11,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88126 : Forces 14 118 13 [1,3,12,5,0,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88127 : Forces 14 118 13 [1,3,0,5,12,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133543 : Forces 14 118 14 [1,3,0,5,0,11,7,10,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133544 : Forces 14 118 14 [1,3,13,5,0,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step133545 : Forces 14 118 14 [1,3,0,5,13,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133546 : Forces 14 118 14 [1,3,0,5,0,11,7,10,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88128 : Forces 14 118 13 [1,3,0,5,0,11,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step133543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133544⟩, True.intro⟩, step133545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88129 : Forces 14 118 13 [1,3,0,5,0,11,7,10,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49855 : Forces 14 118 12 [1,3,0,5,0,11,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step88125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88126⟩, True.intro⟩, step88127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88128⟩, True.intro⟩, step88129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88130 : Forces 14 118 13 [1,3,0,5,0,0,7,10,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88131 : Forces 14 118 13 [1,3,12,5,0,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88132 : Forces 14 118 13 [1,3,0,5,12,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133547 : Forces 14 118 14 [1,3,0,5,0,12,7,10,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133548 : Forces 14 118 14 [1,3,13,5,0,12,7,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133549 : Forces 14 118 14 [1,3,0,5,13,12,7,10,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step133550 : Forces 14 118 14 [1,3,0,5,0,12,7,10,11,9,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step88133 : Forces 14 118 13 [1,3,0,5,0,12,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step133547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133548⟩, True.intro⟩, step133549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88134 : Forces 14 118 13 [1,3,0,5,0,0,7,10,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49856 : Forces 14 118 12 [1,3,0,5,0,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step88130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88131⟩, True.intro⟩, step88132⟩, step88133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49857 : Forces 14 118 12 [1,3,0,5,0,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27010 : Forces 14 118 11 [1,3,0,5,0,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step49852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49853⟩, True.intro⟩, step49854⟩, step49855⟩, True.intro⟩, True.intro⟩, step49856⟩, True.intro⟩, step49857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27011 : Forces 14 118 11 [1,3,0,5,0,0,7,0,10,9,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad25ca41c99e39482c518828c2),(555,p 0x6cd5a862d254a41c99e39482c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step27012 : Forces 14 118 11 [1,3,0,5,0,0,7,0,0,9,10,6,2] [] Required := by
  refine priced 10002 [(294,p 0x1b5ca41c89e39482c518828c2),(294,p 0x1754941c89e39482c418820c2),(588,p 0x1754941c89e394824418820c2),(295,p 0x1754941c89e314824418820c2),(294,p 0x8420294a)] ?_
  decide +kernel

theorem step14088 : Forces 14 118 10 [1,3,0,5,0,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step27006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27007⟩, True.intro⟩, step27008⟩, step27009⟩, True.intro⟩, step27010⟩, step27011⟩, True.intro⟩, step27012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27013 : Forces 14 118 11 [1,3,0,5,0,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step27014 : Forces 14 118 11 [1,3,10,5,0,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step27015 : Forces 14 118 11 [1,3,0,5,10,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27016 : Forces 14 118 11 [1,3,0,5,0,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step27017 : Forces 14 118 11 [1,3,0,5,0,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49858 : Forces 14 118 12 [1,3,0,5,0,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49859 : Forces 14 118 12 [1,3,11,5,0,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88135 : Forces 14 118 13 [1,3,0,5,11,0,7,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step88136 : Forces 14 118 13 [1,3,12,5,11,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step133551 : Forces 14 118 14 [1,3,0,5,11,12,7,0,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step133552 : Forces 14 118 14 [1,3,13,5,11,12,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133553 : Forces 14 118 14 [1,3,0,5,11,12,7,13,10,0,9,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step133554 : Forces 14 118 14 [1,3,0,5,11,12,7,0,10,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step88137 : Forces 14 118 13 [1,3,0,5,11,12,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133553⟩, True.intro⟩, step133554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133555 : Forces 14 118 14 [1,3,0,5,11,0,7,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133556 : Forces 14 118 14 [1,3,13,5,11,0,7,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133557 : Forces 14 118 14 [1,3,0,5,11,13,7,12,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step133558 : Forces 14 118 14 [1,3,0,5,11,0,7,12,10,13,9,6,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step88138 : Forces 14 118 13 [1,3,0,5,11,0,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133556⟩, True.intro⟩, True.intro⟩, step133557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88139 : Forces 14 118 13 [1,3,0,5,11,0,7,0,10,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step49860 : Forces 14 118 12 [1,3,0,5,11,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step88135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88136⟩, True.intro⟩, True.intro⟩, step88137⟩, True.intro⟩, step88138⟩, True.intro⟩, step88139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88140 : Forces 14 118 13 [1,3,0,5,0,11,7,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88141 : Forces 14 118 13 [1,3,12,5,0,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88142 : Forces 14 118 13 [1,3,0,5,12,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133559 : Forces 14 118 14 [1,3,0,5,0,11,7,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133560 : Forces 14 118 14 [1,3,13,5,0,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133561 : Forces 14 118 14 [1,3,0,5,13,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step133562 : Forces 14 118 14 [1,3,0,5,0,11,7,12,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step88143 : Forces 14 118 13 [1,3,0,5,0,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133560⟩, True.intro⟩, step133561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88144 : Forces 14 118 13 [1,3,0,5,0,11,7,0,10,12,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49861 : Forces 14 118 12 [1,3,0,5,0,11,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step88140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88141⟩, True.intro⟩, step88142⟩, True.intro⟩, True.intro⟩, step88143⟩, True.intro⟩, step88144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88145 : Forces 14 118 13 [1,3,0,5,0,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88146 : Forces 14 118 13 [1,3,12,5,0,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88147 : Forces 14 118 13 [1,3,0,5,12,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133563 : Forces 14 118 14 [1,3,0,5,0,12,7,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133564 : Forces 14 118 14 [1,3,13,5,0,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133565 : Forces 14 118 14 [1,3,0,5,13,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133566 : Forces 14 118 14 [1,3,0,5,0,12,7,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step88148 : Forces 14 118 13 [1,3,0,5,0,12,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step133563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133564⟩, True.intro⟩, step133565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88149 : Forces 14 118 13 [1,3,0,5,0,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49862 : Forces 14 118 12 [1,3,0,5,0,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step88145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88146⟩, True.intro⟩, step88147⟩, step88148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49863 : Forces 14 118 12 [1,3,0,5,0,0,7,0,10,11,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x5ca41c9a2394834518828c2),(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step27018 : Forces 14 118 11 [1,3,0,5,0,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step49858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49859⟩, True.intro⟩, step49860⟩, step49861⟩, True.intro⟩, step49862⟩, True.intro⟩, step49863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27019 : Forces 14 118 11 [1,3,0,5,0,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 10002 [(357,p 0x1b5ca41c8a239482c518828c2),(357,p 0x1754941c89e39482c418820c2),(357,p 0x1754941c89e394824418820c2),(358,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step14089 : Forces 14 118 10 [1,3,0,5,0,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step27013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27014⟩, True.intro⟩, step27015⟩, step27016⟩, True.intro⟩, step27017⟩, step27018⟩, step27019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14090 : Forces 14 118 10 [1,3,0,5,0,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14091 : Forces 14 118 10 [1,3,9,5,0,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(175,p 0xdb6a9494154d11ca40c51852882942),(1053,p 0x36daa52504d13462902946),(176,p 0x36aaa52504d13452902946),(526,p 0x1b55529282279a2948),(175,p 0x1b55525282279a2948)] ?_
  decide +kernel

theorem step27020 : Forces 14 118 11 [1,3,0,5,9,0,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step27021 : Forces 14 118 11 [1,3,10,5,9,0,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step27022 : Forces 14 118 11 [1,3,0,5,9,10,0,7,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step49864 : Forces 14 118 12 [1,3,0,5,9,0,10,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step49865 : Forces 14 118 12 [1,3,11,5,9,0,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step49866 : Forces 14 118 12 [1,3,0,5,9,11,10,7,0,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x1b6db2d281493894984a4a34618830c2),(1,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step88150 : Forces 14 118 13 [1,3,0,5,9,0,10,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88151 : Forces 14 118 13 [1,3,12,5,9,0,10,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88152 : Forces 14 118 13 [1,3,0,5,9,12,10,7,11,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x36d9aa48b520528e34518828c2),(172,p 0x1b6cb52452902c518828c2)] ?_
  decide +kernel

theorem step88153 : Forces 14 118 13 [1,3,0,5,9,0,10,7,11,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88154 : Forces 14 118 13 [1,3,0,5,9,0,10,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step49867 : Forces 14 118 12 [1,3,0,5,9,0,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step88150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88151⟩, True.intro⟩, True.intro⟩, step88152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88153⟩, step88154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49868 : Forces 14 118 12 [1,3,0,5,9,0,10,7,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49869 : Forces 14 118 12 [1,3,0,5,9,0,10,7,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27023 : Forces 14 118 11 [1,3,0,5,9,0,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49865⟩, True.intro⟩, True.intro⟩, step49866⟩, True.intro⟩, True.intro⟩, step49867⟩, step49868⟩, step49869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49870 : Forces 14 118 12 [1,3,0,5,9,0,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step49871 : Forces 14 118 12 [1,3,11,5,9,0,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step49872 : Forces 14 118 12 [1,3,0,5,9,11,0,7,10,0,0,6,2] [] Required := by
  refine priced 98 [(3,p 0x36d9aa48c520a92730939449c834618830c2),(1,p 0x36d9aa48b520a92730839439c834618830c2),(4,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step88155 : Forces 14 118 13 [1,3,0,5,9,0,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88156 : Forces 14 118 13 [1,3,12,5,9,0,11,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88157 : Forces 14 118 13 [1,3,0,5,9,12,11,7,10,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x36d9aa48b520528e34518828c2),(172,p 0x1b6cb52452902c518828c2)] ?_
  decide +kernel

theorem step88158 : Forces 14 118 13 [1,3,0,5,9,0,11,7,10,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88159 : Forces 14 118 13 [1,3,0,5,9,0,11,7,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49873 : Forces 14 118 12 [1,3,0,5,9,0,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step88155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88156⟩, True.intro⟩, True.intro⟩, step88157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88158⟩, step88159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49874 : Forces 14 118 12 [1,3,0,5,9,0,0,7,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step49875 : Forces 14 118 12 [1,3,0,5,9,0,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27024 : Forces 14 118 11 [1,3,0,5,9,0,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49871⟩, True.intro⟩, True.intro⟩, step49872⟩, step49873⟩, True.intro⟩, True.intro⟩, step49874⟩, step49875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27025 : Forces 14 118 11 [1,3,0,5,9,0,0,7,0,10,0,6,2] [] Required := by
  refine priced 9999 [(345,p 0x6cd5a8d9894154c8314418834518828c2),(345,p 0x6cd5a8d9694154c8314398834518828c2),(344,p 0x6cd5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step49876 : Forces 14 118 12 [1,3,0,5,9,0,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step49877 : Forces 14 118 12 [1,3,11,5,9,0,0,7,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49878 : Forces 14 118 12 [1,3,0,5,9,11,0,7,0,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0x1b6cc4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step49879 : Forces 14 118 12 [1,3,0,5,9,0,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step49880 : Forces 14 118 12 [1,3,0,5,9,0,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step49881 : Forces 14 118 12 [1,3,0,5,9,0,0,7,0,11,10,6,2] [] Required := by
  refine priced 10003 [(625,p 0xd9894154c8314418834518828c2),(312,p 0xb94941344831439882c518828c2),(105,p 0xb94941344731431882c518828c2)] ?_
  decide +kernel

theorem step27026 : Forces 14 118 11 [1,3,0,5,9,0,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step49876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49877⟩, True.intro⟩, True.intro⟩, step49878⟩, step49879⟩, True.intro⟩, step49880⟩, step49881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14092 : Forces 14 118 10 [1,3,0,5,9,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27021⟩, True.intro⟩, True.intro⟩, step27022⟩, step27023⟩, True.intro⟩, step27024⟩, step27025⟩, step27026⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
