import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26957 : Forces 14 118 11 [1,3,0,5,0,7,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26958 : Forces 14 118 11 [1,3,10,5,0,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(488,p 0x6db5ca4a0890730d18a40a51852882942),(1219,p 0xdaaa9294111ce61a2948),(244,p 0x36aa64a50447398314a),(1220,p 0x2eaa64a50447398314a),(975,p 0xbaa4a52)] ?_
  decide +kernel

theorem step26959 : Forces 14 118 11 [1,3,0,5,10,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step49708 : Forces 14 118 12 [1,3,0,5,0,7,10,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49709 : Forces 14 118 12 [1,3,11,5,0,7,10,9,0,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step49710 : Forces 14 118 12 [1,3,0,5,11,7,10,9,0,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x1b6db2d281493894984a4a34618830c2),(1,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step87870 : Forces 14 118 13 [1,3,0,5,0,7,10,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87871 : Forces 14 118 13 [1,3,12,5,0,7,10,9,11,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step87872 : Forces 14 118 13 [1,3,0,5,12,7,10,9,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step133383 : Forces 14 118 14 [1,3,0,5,0,7,10,9,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133384 : Forces 14 118 14 [1,3,13,5,0,7,10,9,11,12,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step133385 : Forces 14 118 14 [1,3,0,5,13,7,10,9,11,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step133386 : Forces 14 118 14 [1,3,0,5,0,7,10,9,11,12,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step87873 : Forces 14 118 13 [1,3,0,5,0,7,10,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step133383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133384⟩, True.intro⟩, step133385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87874 : Forces 14 118 13 [1,3,0,5,0,7,10,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49711 : Forces 14 118 12 [1,3,0,5,0,7,10,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step87870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87871⟩, True.intro⟩, step87872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87873⟩, step87874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87875 : Forces 14 118 13 [1,3,0,5,0,7,10,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87876 : Forces 14 118 13 [1,3,12,5,0,7,10,9,0,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step87877 : Forces 14 118 13 [1,3,0,5,12,7,10,9,0,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step133387 : Forces 14 118 14 [1,3,0,5,0,7,10,9,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133388 : Forces 14 118 14 [1,3,13,5,0,7,10,9,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133389 : Forces 14 118 14 [1,3,0,5,13,7,10,9,12,11,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133390 : Forces 14 118 14 [1,3,0,5,0,7,10,9,12,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87878 : Forces 14 118 13 [1,3,0,5,0,7,10,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step133387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133388⟩, True.intro⟩, step133389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133391 : Forces 14 118 14 [1,3,0,5,0,7,10,9,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step133392 : Forces 14 118 14 [1,3,13,5,0,7,10,9,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133393 : Forces 14 118 14 [1,3,0,5,13,7,10,9,0,11,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step160869 : Forces 14 118 15 [1,3,0,5,0,7,10,9,13,11,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step160870 : Forces 14 118 15 [1,3,14,5,0,7,10,9,13,11,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step160871 : Forces 14 118 15 [1,3,0,5,14,7,10,9,13,11,12,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step133394 : Forces 14 118 14 [1,3,0,5,0,7,10,9,13,11,12,6,2] [] Required := by
  refine splitGap ?_ step160869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160870⟩, True.intro⟩, step160871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87879 : Forces 14 118 13 [1,3,0,5,0,7,10,9,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step133391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133392⟩, True.intro⟩, step133393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49712 : Forces 14 118 12 [1,3,0,5,0,7,10,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step87875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87876⟩, True.intro⟩, step87877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87878⟩, True.intro⟩, step87879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49713 : Forces 14 118 12 [1,3,0,5,0,7,10,9,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step26960 : Forces 14 118 11 [1,3,0,5,0,7,10,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49709⟩, True.intro⟩, step49710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49711⟩, step49712⟩, step49713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49714 : Forces 14 118 12 [1,3,0,5,0,7,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49715 : Forces 14 118 12 [1,3,11,5,0,7,0,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step49716 : Forces 14 118 12 [1,3,0,5,11,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 98 [(3,p 0x36d9aa48c520a92730939449c834618830c2),(1,p 0x36d9aa48b520a92730839439c834618830c2),(4,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step87880 : Forces 14 118 13 [1,3,0,5,0,7,11,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87881 : Forces 14 118 13 [1,3,12,5,0,7,11,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step87882 : Forces 14 118 13 [1,3,0,5,12,7,11,9,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step133395 : Forces 14 118 14 [1,3,0,5,0,7,11,9,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133396 : Forces 14 118 14 [1,3,13,5,0,7,11,9,10,12,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133397 : Forces 14 118 14 [1,3,0,5,13,7,11,9,10,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133398 : Forces 14 118 14 [1,3,0,5,0,7,11,9,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step87883 : Forces 14 118 13 [1,3,0,5,0,7,11,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step133395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133396⟩, True.intro⟩, step133397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87884 : Forces 14 118 13 [1,3,0,5,0,7,11,9,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step49717 : Forces 14 118 12 [1,3,0,5,0,7,11,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step87880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87881⟩, True.intro⟩, step87882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87883⟩, step87884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87885 : Forces 14 118 13 [1,3,0,5,0,7,0,9,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step87886 : Forces 14 118 13 [1,3,12,5,0,7,0,9,10,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step87887 : Forces 14 118 13 [1,3,0,5,12,7,0,9,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step87888 : Forces 14 118 13 [1,3,0,5,0,7,12,9,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87889 : Forces 14 118 13 [1,3,0,5,0,7,0,9,10,11,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49718 : Forces 14 118 12 [1,3,0,5,0,7,0,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step87885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87886⟩, True.intro⟩, step87887⟩, True.intro⟩, step87888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49719 : Forces 14 118 12 [1,3,0,5,0,7,0,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step26961 : Forces 14 118 11 [1,3,0,5,0,7,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49715⟩, True.intro⟩, step49716⟩, True.intro⟩, step49717⟩, True.intro⟩, True.intro⟩, step49718⟩, step49719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49720 : Forces 14 118 12 [1,3,0,5,0,7,0,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49721 : Forces 14 118 12 [1,3,11,5,0,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step49722 : Forces 14 118 12 [1,3,0,5,11,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0a94730939441c834618830c2),(500,p 0x366ad46cb4a0992730839441c834618830c2),(667,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step87890 : Forces 14 118 13 [1,3,0,5,0,7,11,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87891 : Forces 14 118 13 [1,3,12,5,0,7,11,9,0,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step87892 : Forces 14 118 13 [1,3,0,5,12,7,11,9,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step133399 : Forces 14 118 14 [1,3,0,5,0,7,11,9,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133400 : Forces 14 118 14 [1,3,13,5,0,7,11,9,12,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133401 : Forces 14 118 14 [1,3,0,5,13,7,11,9,12,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133402 : Forces 14 118 14 [1,3,0,5,0,7,11,9,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87893 : Forces 14 118 13 [1,3,0,5,0,7,11,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step133399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133400⟩, True.intro⟩, step133401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87894 : Forces 14 118 13 [1,3,0,5,0,7,11,9,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step49723 : Forces 14 118 12 [1,3,0,5,0,7,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step87890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87891⟩, True.intro⟩, step87892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87893⟩, True.intro⟩, step87894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87895 : Forces 14 118 13 [1,3,0,5,0,7,0,9,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step87896 : Forces 14 118 13 [1,3,12,5,0,7,0,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step87897 : Forces 14 118 13 [1,3,0,5,12,7,0,9,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step87898 : Forces 14 118 13 [1,3,0,5,0,7,12,9,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87899 : Forces 14 118 13 [1,3,0,5,0,7,0,9,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49724 : Forces 14 118 12 [1,3,0,5,0,7,0,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step87895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87896⟩, True.intro⟩, step87897⟩, True.intro⟩, step87898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87900 : Forces 14 118 13 [1,3,0,5,0,7,0,9,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step87901 : Forces 14 118 13 [1,3,12,5,0,7,0,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87902 : Forces 14 118 13 [1,3,0,5,12,7,0,9,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step87903 : Forces 14 118 13 [1,3,0,5,0,7,12,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step87904 : Forces 14 118 13 [1,3,0,5,0,7,0,9,12,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49725 : Forces 14 118 12 [1,3,0,5,0,7,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step87900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87901⟩, True.intro⟩, step87902⟩, True.intro⟩, step87903⟩, True.intro⟩, step87904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26962 : Forces 14 118 11 [1,3,0,5,0,7,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step49720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49721⟩, True.intro⟩, step49722⟩, True.intro⟩, step49723⟩, True.intro⟩, step49724⟩, True.intro⟩, step49725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49726 : Forces 14 118 12 [1,3,0,5,0,7,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49727 : Forces 14 118 12 [1,3,11,5,0,7,0,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49728 : Forces 14 118 12 [1,3,0,5,11,7,0,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step49729 : Forces 14 118 12 [1,3,0,5,0,7,11,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87905 : Forces 14 118 13 [1,3,0,5,0,7,0,9,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87906 : Forces 14 118 13 [1,3,12,5,0,7,0,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step87907 : Forces 14 118 13 [1,3,0,5,12,7,0,9,11,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133403 : Forces 14 118 14 [1,3,0,5,0,7,12,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133404 : Forces 14 118 14 [1,3,13,5,0,7,12,9,11,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133405 : Forces 14 118 14 [1,3,0,5,13,7,12,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step160872 : Forces 14 118 15 [1,3,0,5,0,7,12,9,11,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step160873 : Forces 14 118 15 [1,3,14,5,0,7,12,9,11,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step160874 : Forces 14 118 15 [1,3,0,5,14,7,12,9,11,13,10,6,2] [] Required := by
  refine collision 4 8 8 13 42 ?_
  decide +kernel

theorem step133406 : Forces 14 118 14 [1,3,0,5,0,7,12,9,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step160872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160873⟩, True.intro⟩, step160874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87908 : Forces 14 118 13 [1,3,0,5,0,7,12,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step133403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133404⟩, True.intro⟩, step133405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133407 : Forces 14 118 14 [1,3,0,5,0,7,0,9,11,12,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step133408 : Forces 14 118 14 [1,3,13,5,0,7,0,9,11,12,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133409 : Forces 14 118 14 [1,3,0,5,13,7,0,9,11,12,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step133410 : Forces 14 118 14 [1,3,0,5,0,7,13,9,11,12,10,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step87909 : Forces 14 118 13 [1,3,0,5,0,7,0,9,11,12,10,6,2] [] Required := by
  refine splitGap ?_ step133407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133408⟩, True.intro⟩, step133409⟩, True.intro⟩, step133410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49730 : Forces 14 118 12 [1,3,0,5,0,7,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step87905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87906⟩, True.intro⟩, step87907⟩, True.intro⟩, step87908⟩, True.intro⟩, True.intro⟩, step87909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87910 : Forces 14 118 13 [1,3,0,5,0,7,0,9,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step87911 : Forces 14 118 13 [1,3,12,5,0,7,0,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step133411 : Forces 14 118 14 [1,3,0,5,12,7,0,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step133412 : Forces 14 118 14 [1,3,13,5,12,7,0,9,0,11,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133413 : Forces 14 118 14 [1,3,0,5,12,7,13,9,0,11,10,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133414 : Forces 14 118 14 [1,3,0,5,12,7,0,9,13,11,10,6,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step87912 : Forces 14 118 13 [1,3,0,5,12,7,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step133411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133413⟩, True.intro⟩, step133414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87913 : Forces 14 118 13 [1,3,0,5,0,7,12,9,0,11,10,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step87914 : Forces 14 118 13 [1,3,0,5,0,7,0,9,12,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49731 : Forces 14 118 12 [1,3,0,5,0,7,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step87910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87911⟩, True.intro⟩, step87912⟩, True.intro⟩, step87913⟩, True.intro⟩, step87914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26963 : Forces 14 118 11 [1,3,0,5,0,7,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step49726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49727⟩, True.intro⟩, step49728⟩, True.intro⟩, step49729⟩, True.intro⟩, step49730⟩, step49731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14078 : Forces 14 118 10 [1,3,0,5,0,7,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step26957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26958⟩, True.intro⟩, step26959⟩, True.intro⟩, step26960⟩, True.intro⟩, step26961⟩, step26962⟩, step26963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26964 : Forces 14 118 11 [1,3,0,5,0,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26965 : Forces 14 118 11 [1,3,10,5,0,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step26966 : Forces 14 118 11 [1,3,0,5,10,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step49732 : Forces 14 118 12 [1,3,0,5,0,7,10,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49733 : Forces 14 118 12 [1,3,11,5,0,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa495290712830f1ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c62902946),(834,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step49734 : Forces 14 118 12 [1,3,0,5,11,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa497290712830941442083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step87915 : Forces 14 118 13 [1,3,0,5,0,7,10,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87916 : Forces 14 118 13 [1,3,12,5,0,7,10,11,9,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step87917 : Forces 14 118 13 [1,3,0,5,12,7,10,11,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step87918 : Forces 14 118 13 [1,3,0,5,0,7,10,11,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87919 : Forces 14 118 13 [1,3,0,5,0,7,10,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49735 : Forces 14 118 12 [1,3,0,5,0,7,10,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step87915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87916⟩, True.intro⟩, step87917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87918⟩, step87919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87920 : Forces 14 118 13 [1,3,0,5,0,7,10,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87921 : Forces 14 118 13 [1,3,12,5,0,7,10,0,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step87922 : Forces 14 118 13 [1,3,0,5,12,7,10,0,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133415 : Forces 14 118 14 [1,3,0,5,0,7,10,12,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133416 : Forces 14 118 14 [1,3,13,5,0,7,10,12,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133417 : Forces 14 118 14 [1,3,0,5,13,7,10,12,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step133418 : Forces 14 118 14 [1,3,0,5,0,7,10,12,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87923 : Forces 14 118 13 [1,3,0,5,0,7,10,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step133415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133416⟩, True.intro⟩, step133417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87924 : Forces 14 118 13 [1,3,0,5,0,7,10,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49736 : Forces 14 118 12 [1,3,0,5,0,7,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step87920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87921⟩, True.intro⟩, step87922⟩, True.intro⟩, True.intro⟩, step87923⟩, True.intro⟩, True.intro⟩, step87924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49737 : Forces 14 118 12 [1,3,0,5,0,7,10,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step26967 : Forces 14 118 11 [1,3,0,5,0,7,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49733⟩, True.intro⟩, step49734⟩, True.intro⟩, True.intro⟩, step49735⟩, True.intro⟩, step49736⟩, step49737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49738 : Forces 14 118 12 [1,3,0,5,0,7,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49739 : Forces 14 118 12 [1,3,11,5,0,7,0,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step49740 : Forces 14 118 12 [1,3,0,5,11,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 98 [(3,p 0x36d9aa48c520a92730939449c834618830c2),(1,p 0x36d9aa48b520a92730839439c834618830c2),(4,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step87925 : Forces 14 118 13 [1,3,0,5,0,7,11,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87926 : Forces 14 118 13 [1,3,12,5,0,7,11,10,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step87927 : Forces 14 118 13 [1,3,0,5,12,7,11,10,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step87928 : Forces 14 118 13 [1,3,0,5,0,7,11,10,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87929 : Forces 14 118 13 [1,3,0,5,0,7,11,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49741 : Forces 14 118 12 [1,3,0,5,0,7,11,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step87925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87926⟩, True.intro⟩, step87927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87928⟩, step87929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87930 : Forces 14 118 13 [1,3,0,5,0,7,0,10,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step87931 : Forces 14 118 13 [1,3,12,5,0,7,0,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step87932 : Forces 14 118 13 [1,3,0,5,12,7,0,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step87933 : Forces 14 118 13 [1,3,0,5,0,7,12,10,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step87934 : Forces 14 118 13 [1,3,0,5,0,7,0,10,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49742 : Forces 14 118 12 [1,3,0,5,0,7,0,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step87930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87931⟩, True.intro⟩, step87932⟩, True.intro⟩, step87933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49743 : Forces 14 118 12 [1,3,0,5,0,7,0,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step26968 : Forces 14 118 11 [1,3,0,5,0,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49739⟩, True.intro⟩, step49740⟩, True.intro⟩, step49741⟩, True.intro⟩, True.intro⟩, step49742⟩, step49743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49744 : Forces 14 118 12 [1,3,0,5,0,7,0,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step49745 : Forces 14 118 12 [1,3,11,5,0,7,0,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step49746 : Forces 14 118 12 [1,3,0,5,11,7,0,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step87935 : Forces 14 118 13 [1,3,0,5,0,7,11,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87936 : Forces 14 118 13 [1,3,12,5,0,7,11,0,9,10,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1b356a1ab495290712830f1ca40c51862883142),(1429,p 0xd96b51321071a2948)] ?_
  decide +kernel

theorem step87937 : Forces 14 118 13 [1,3,0,5,12,7,11,0,9,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step133419 : Forces 14 118 14 [1,3,0,5,0,7,11,12,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133420 : Forces 14 118 14 [1,3,13,5,0,7,11,12,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133421 : Forces 14 118 14 [1,3,0,5,13,7,11,12,9,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133422 : Forces 14 118 14 [1,3,0,5,0,7,11,12,9,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87938 : Forces 14 118 13 [1,3,0,5,0,7,11,12,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step133419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133420⟩, True.intro⟩, step133421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87939 : Forces 14 118 13 [1,3,0,5,0,7,11,0,9,10,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49747 : Forces 14 118 12 [1,3,0,5,0,7,11,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step87935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87936⟩, True.intro⟩, step87937⟩, True.intro⟩, True.intro⟩, step87938⟩, True.intro⟩, True.intro⟩, step87939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87940 : Forces 14 118 13 [1,3,0,5,0,7,0,11,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step87941 : Forces 14 118 13 [1,3,12,5,0,7,0,11,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step87942 : Forces 14 118 13 [1,3,0,5,12,7,0,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step87943 : Forces 14 118 13 [1,3,0,5,0,7,12,11,9,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step87944 : Forces 14 118 13 [1,3,0,5,0,7,0,11,9,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step49748 : Forces 14 118 12 [1,3,0,5,0,7,0,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step87940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87941⟩, True.intro⟩, step87942⟩, True.intro⟩, step87943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49749 : Forces 14 118 12 [1,3,0,5,0,7,0,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step26969 : Forces 14 118 11 [1,3,0,5,0,7,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step49744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49745⟩, True.intro⟩, step49746⟩, True.intro⟩, step49747⟩, step49748⟩, True.intro⟩, True.intro⟩, step49749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49750 : Forces 14 118 12 [1,3,0,5,0,7,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49751 : Forces 14 118 12 [1,3,11,5,0,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49752 : Forces 14 118 12 [1,3,0,5,11,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step49753 : Forces 14 118 12 [1,3,0,5,0,7,11,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87945 : Forces 14 118 13 [1,3,0,5,0,7,0,11,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87946 : Forces 14 118 13 [1,3,12,5,0,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step87947 : Forces 14 118 13 [1,3,0,5,12,7,0,11,9,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133423 : Forces 14 118 14 [1,3,0,5,0,7,12,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133424 : Forces 14 118 14 [1,3,13,5,0,7,12,11,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133425 : Forces 14 118 14 [1,3,0,5,13,7,12,11,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step133426 : Forces 14 118 14 [1,3,0,5,0,7,12,11,9,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step87948 : Forces 14 118 13 [1,3,0,5,0,7,12,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step133423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133424⟩, True.intro⟩, step133425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87949 : Forces 14 118 13 [1,3,0,5,0,7,0,11,9,12,10,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49754 : Forces 14 118 12 [1,3,0,5,0,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step87945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87946⟩, True.intro⟩, step87947⟩, True.intro⟩, step87948⟩, True.intro⟩, True.intro⟩, step87949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49755 : Forces 14 118 12 [1,3,0,5,0,7,0,0,9,11,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step26970 : Forces 14 118 11 [1,3,0,5,0,7,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step49750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49751⟩, True.intro⟩, step49752⟩, True.intro⟩, step49753⟩, step49754⟩, True.intro⟩, step49755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14079 : Forces 14 118 10 [1,3,0,5,0,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step26964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26965⟩, True.intro⟩, step26966⟩, True.intro⟩, step26967⟩, step26968⟩, True.intro⟩, step26969⟩, step26970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26971 : Forces 14 118 11 [1,3,0,5,0,7,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step26972 : Forces 14 118 11 [1,3,10,5,0,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a2aaa641cc3c62902946),(1,p 0xd9ab51555320e61e3148),(1,p 0xd96b5154d11ce61a3148),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step26973 : Forces 14 118 11 [1,3,0,5,10,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step49756 : Forces 14 118 12 [1,3,0,5,0,7,10,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49757 : Forces 14 118 12 [1,3,11,5,0,7,10,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8aa6420e21061a3148)] ?_
  decide +kernel

theorem step49758 : Forces 14 118 12 [1,3,0,5,11,7,10,0,0,9,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x366ad46d72907128308414420834618830c2),(1,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51754941c420c24418820c2)] ?_
  decide +kernel

theorem step87950 : Forces 14 118 13 [1,3,0,5,0,7,10,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87951 : Forces 14 118 13 [1,3,12,5,0,7,10,11,0,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step87952 : Forces 14 118 13 [1,3,0,5,12,7,10,11,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step87953 : Forces 14 118 13 [1,3,0,5,0,7,10,11,12,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87954 : Forces 14 118 13 [1,3,0,5,0,7,10,11,0,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step49759 : Forces 14 118 12 [1,3,0,5,0,7,10,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step87950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87951⟩, True.intro⟩, step87952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87953⟩, True.intro⟩, step87954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87955 : Forces 14 118 13 [1,3,0,5,0,7,10,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87956 : Forces 14 118 13 [1,3,12,5,0,7,10,0,11,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step87957 : Forces 14 118 13 [1,3,0,5,12,7,10,0,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133427 : Forces 14 118 14 [1,3,0,5,0,7,10,12,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133428 : Forces 14 118 14 [1,3,13,5,0,7,10,12,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step133429 : Forces 14 118 14 [1,3,0,5,13,7,10,12,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step133430 : Forces 14 118 14 [1,3,0,5,0,7,10,12,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step87958 : Forces 14 118 13 [1,3,0,5,0,7,10,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step133427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133428⟩, True.intro⟩, step133429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87959 : Forces 14 118 13 [1,3,0,5,0,7,10,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49760 : Forces 14 118 12 [1,3,0,5,0,7,10,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step87955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87956⟩, True.intro⟩, step87957⟩, True.intro⟩, True.intro⟩, step87958⟩, True.intro⟩, True.intro⟩, step87959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49761 : Forces 14 118 12 [1,3,0,5,0,7,10,0,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step26974 : Forces 14 118 11 [1,3,0,5,0,7,10,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step49756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49757⟩, True.intro⟩, step49758⟩, True.intro⟩, True.intro⟩, step49759⟩, step49760⟩, True.intro⟩, step49761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49762 : Forces 14 118 12 [1,3,0,5,0,7,0,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49763 : Forces 14 118 12 [1,3,11,5,0,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step49764 : Forces 14 118 12 [1,3,0,5,11,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0a94730939441c834618830c2),(500,p 0x366ad46cb4a0992730839441c834618830c2),(667,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step87960 : Forces 14 118 13 [1,3,0,5,0,7,11,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87961 : Forces 14 118 13 [1,3,12,5,0,7,11,10,0,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step87962 : Forces 14 118 13 [1,3,0,5,12,7,11,10,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step87963 : Forces 14 118 13 [1,3,0,5,0,7,11,10,12,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87964 : Forces 14 118 13 [1,3,0,5,0,7,11,10,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49765 : Forces 14 118 12 [1,3,0,5,0,7,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step87960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87961⟩, True.intro⟩, step87962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87963⟩, True.intro⟩, step87964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87965 : Forces 14 118 13 [1,3,0,5,0,7,0,10,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step87966 : Forces 14 118 13 [1,3,12,5,0,7,0,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step87967 : Forces 14 118 13 [1,3,0,5,12,7,0,10,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step133431 : Forces 14 118 14 [1,3,0,5,0,7,12,10,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133432 : Forces 14 118 14 [1,3,13,5,0,7,12,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133433 : Forces 14 118 14 [1,3,0,5,13,7,12,10,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step133434 : Forces 14 118 14 [1,3,0,5,0,7,12,10,11,9,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87968 : Forces 14 118 13 [1,3,0,5,0,7,12,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step133431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133432⟩, True.intro⟩, step133433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87969 : Forces 14 118 13 [1,3,0,5,0,7,0,10,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49766 : Forces 14 118 12 [1,3,0,5,0,7,0,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step87965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87966⟩, True.intro⟩, step87967⟩, True.intro⟩, step87968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49767 : Forces 14 118 12 [1,3,0,5,0,7,0,10,0,9,11,6,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26975 : Forces 14 118 11 [1,3,0,5,0,7,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step49762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49763⟩, True.intro⟩, step49764⟩, True.intro⟩, step49765⟩, True.intro⟩, step49766⟩, True.intro⟩, step49767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49768 : Forces 14 118 12 [1,3,0,5,0,7,0,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step49769 : Forces 14 118 12 [1,3,11,5,0,7,0,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step49770 : Forces 14 118 12 [1,3,0,5,11,7,0,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step87970 : Forces 14 118 13 [1,3,0,5,0,7,11,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87971 : Forces 14 118 13 [1,3,12,5,0,7,11,0,10,9,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1b356a1ab495290712830f1ca40c51862883142),(1429,p 0xd96b51321071a2948)] ?_
  decide +kernel

theorem step87972 : Forces 14 118 13 [1,3,0,5,12,7,11,0,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step133435 : Forces 14 118 14 [1,3,0,5,0,7,11,12,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133436 : Forces 14 118 14 [1,3,13,5,0,7,11,12,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step133437 : Forces 14 118 14 [1,3,0,5,13,7,11,12,10,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step133438 : Forces 14 118 14 [1,3,0,5,0,7,11,12,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step87973 : Forces 14 118 13 [1,3,0,5,0,7,11,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step133435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133436⟩, True.intro⟩, step133437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87974 : Forces 14 118 13 [1,3,0,5,0,7,11,0,10,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step49771 : Forces 14 118 12 [1,3,0,5,0,7,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step87970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87971⟩, True.intro⟩, step87972⟩, True.intro⟩, True.intro⟩, step87973⟩, True.intro⟩, True.intro⟩, step87974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87975 : Forces 14 118 13 [1,3,0,5,0,7,0,11,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step87976 : Forces 14 118 13 [1,3,12,5,0,7,0,11,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step87977 : Forces 14 118 13 [1,3,0,5,12,7,0,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step87978 : Forces 14 118 13 [1,3,0,5,0,7,12,11,10,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step87979 : Forces 14 118 13 [1,3,0,5,0,7,0,11,10,9,12,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step49772 : Forces 14 118 12 [1,3,0,5,0,7,0,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step87975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87976⟩, True.intro⟩, step87977⟩, True.intro⟩, step87978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49773 : Forces 14 118 12 [1,3,0,5,0,7,0,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step26976 : Forces 14 118 11 [1,3,0,5,0,7,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step49768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49769⟩, True.intro⟩, step49770⟩, True.intro⟩, step49771⟩, step49772⟩, True.intro⟩, True.intro⟩, step49773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26977 : Forces 14 118 11 [1,3,0,5,0,7,0,0,0,9,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14080 : Forces 14 118 10 [1,3,0,5,0,7,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step26971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26972⟩, True.intro⟩, step26973⟩, True.intro⟩, step26974⟩, step26975⟩, step26976⟩, True.intro⟩, step26977⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
