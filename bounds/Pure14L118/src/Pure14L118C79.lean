import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13071 : Forces 14 118 10 [1,6,0,4,0,0,8,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13072 : Forces 14 118 10 [1,6,9,4,0,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdb6aaa4a0e44d18a40a51852882942),(1,p 0x1b5554c841c7962948)] ?_
  decide +kernel

theorem step13073 : Forces 14 118 10 [1,6,0,4,9,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(221,p 0xdb6dae520e4c8314418834518828c2),(294,p 0xdb6daa520e4c8314418834518828c2),(220,p 0xdb6daa520e4c8314398834518828c2),(294,p 0xdb6caa4a0e44731439882c518828c2),(74,p 0x6d54c8420318c),(294,p 0x316b264210)] ?_
  decide +kernel

theorem step24488 : Forces 14 118 11 [1,6,0,4,0,9,8,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24489 : Forces 14 118 11 [1,6,10,4,0,9,8,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step24490 : Forces 14 118 11 [1,6,0,4,10,9,8,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(417,p 0x6db6d92907128308414420834518828c2),(416,p 0x1b6d954941c4a0c2c418820c2),(417,p 0x1b6554c941c420c2c418820c2)] ?_
  decide +kernel

theorem step45344 : Forces 14 118 12 [1,6,0,4,0,9,8,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45345 : Forces 14 118 12 [1,6,11,4,0,9,8,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45346 : Forces 14 118 12 [1,6,0,4,11,9,8,10,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step83854 : Forces 14 118 13 [1,6,0,4,0,9,8,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83855 : Forces 14 118 13 [1,6,12,4,0,9,8,10,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step83856 : Forces 14 118 13 [1,6,0,4,12,9,8,10,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step131345 : Forces 14 118 14 [1,6,0,4,0,9,8,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step131346 : Forces 14 118 14 [1,6,13,4,0,9,8,10,11,12,0,2,3] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step131347 : Forces 14 118 14 [1,6,0,4,13,9,8,10,11,12,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131348 : Forces 14 118 14 [1,6,0,4,0,9,8,10,11,12,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step83857 : Forces 14 118 13 [1,6,0,4,0,9,8,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131346⟩, True.intro⟩, step131347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83858 : Forces 14 118 13 [1,6,0,4,0,9,8,10,11,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step45347 : Forces 14 118 12 [1,6,0,4,0,9,8,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step83854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83855⟩, True.intro⟩, step83856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83857⟩, step83858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45348 : Forces 14 118 12 [1,6,0,4,0,9,8,10,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step45349 : Forces 14 118 12 [1,6,0,4,0,9,8,10,0,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b64a4a04a4e25261e39482c418820c2),(1,p 0xdaa4a5025271e394824418820c2)] ?_
  decide +kernel

theorem step24491 : Forces 14 118 11 [1,6,0,4,0,9,8,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45345⟩, True.intro⟩, step45346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45347⟩, step45348⟩, step45349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45350 : Forces 14 118 12 [1,6,0,4,0,9,8,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45351 : Forces 14 118 12 [1,6,11,4,0,9,8,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step45352 : Forces 14 118 12 [1,6,0,4,11,9,8,0,10,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step83859 : Forces 14 118 13 [1,6,0,4,0,9,8,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83860 : Forces 14 118 13 [1,6,12,4,0,9,8,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step83861 : Forces 14 118 13 [1,6,0,4,12,9,8,11,10,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step83862 : Forces 14 118 13 [1,6,0,4,0,9,8,11,10,12,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad4356922394834518828c2),(435,p 0x366ad431691e39482c418820c2),(434,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step83863 : Forces 14 118 13 [1,6,0,4,0,9,8,11,10,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step45353 : Forces 14 118 12 [1,6,0,4,0,9,8,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step83859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83860⟩, True.intro⟩, step83861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83862⟩, step83863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45354 : Forces 14 118 12 [1,6,0,4,0,9,8,0,10,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad435692a520e25061e394834518828c2),(1,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step45355 : Forces 14 118 12 [1,6,0,4,0,9,8,0,10,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b31492a4a0e25061e39482c418820c2),(1,p 0x1b2949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step24492 : Forces 14 118 11 [1,6,0,4,0,9,8,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45351⟩, True.intro⟩, step45352⟩, True.intro⟩, True.intro⟩, step45353⟩, True.intro⟩, step45354⟩, step45355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24493 : Forces 14 118 11 [1,6,0,4,0,9,8,0,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x6cd5a8daa520e250622394834518828c2),(435,p 0x6cd5a8caa4a0e25061e39482c418820c2),(434,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24494 : Forces 14 118 11 [1,6,0,4,0,9,8,0,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step13074 : Forces 14 118 10 [1,6,0,4,0,9,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24489⟩, True.intro⟩, step24490⟩, True.intro⟩, True.intro⟩, step24491⟩, step24492⟩, step24493⟩, step24494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24495 : Forces 14 118 11 [1,6,0,4,0,0,8,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step24496 : Forces 14 118 11 [1,6,10,4,0,0,8,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step24497 : Forces 14 118 11 [1,6,0,4,10,0,8,9,0,0,0,2,3] [] Required := by
  refine priced 9998 [(368,p 0x6db6cb4a0524e4c8314418834518828c2),(367,p 0x6db6ca4a0524e4c8314398834518828c2),(294,p 0x6db5ca4a04a4e44731439882c518828c2),(221,p 0x1b5494a4318c),(294,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step45356 : Forces 14 118 12 [1,6,0,4,0,10,8,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45357 : Forces 14 118 12 [1,6,11,4,0,10,8,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45358 : Forces 14 118 12 [1,6,0,4,11,10,8,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step83864 : Forces 14 118 13 [1,6,0,4,0,10,8,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83865 : Forces 14 118 13 [1,6,12,4,0,10,8,9,11,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step83866 : Forces 14 118 13 [1,6,0,4,12,10,8,9,11,0,0,2,3] [] Required := by
  refine priced 10004 [(938,p 0x36d9aa48a520528e2c518828c2),(312,p 0xdaa529224418818c2),(625,p 0x5ad6)] ?_
  decide +kernel

theorem step131349 : Forces 14 118 14 [1,6,0,4,0,10,8,9,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step131350 : Forces 14 118 14 [1,6,13,4,0,10,8,9,11,12,0,2,3] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step131351 : Forces 14 118 14 [1,6,0,4,13,10,8,9,11,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step131352 : Forces 14 118 14 [1,6,0,4,0,10,8,9,11,12,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step83867 : Forces 14 118 13 [1,6,0,4,0,10,8,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131350⟩, True.intro⟩, step131351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83868 : Forces 14 118 13 [1,6,0,4,0,10,8,9,11,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45359 : Forces 14 118 12 [1,6,0,4,0,10,8,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step83864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83865⟩, True.intro⟩, step83866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83867⟩, step83868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45360 : Forces 14 118 12 [1,6,0,4,0,10,8,9,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step83869 : Forces 14 118 13 [1,6,0,4,0,10,8,9,0,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step83870 : Forces 14 118 13 [1,6,12,4,0,10,8,9,0,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83871 : Forces 14 118 13 [1,6,0,4,12,10,8,9,0,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159896 : Forces 14 118 15 [1,6,0,4,0,10,8,9,12,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159897 : Forces 14 118 15 [1,6,14,4,0,10,8,9,12,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step159898 : Forces 14 118 15 [1,6,0,4,14,10,8,9,12,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step159899 : Forces 14 118 15 [1,6,0,4,0,10,8,9,12,14,11,2,3] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step131353 : Forces 14 118 14 [1,6,0,4,0,10,8,9,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step159896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159897⟩, True.intro⟩, step159898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83872 : Forces 14 118 13 [1,6,0,4,0,10,8,9,12,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131353
  decide +kernel

theorem step83873 : Forces 14 118 13 [1,6,0,4,0,10,8,9,0,12,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step45361 : Forces 14 118 12 [1,6,0,4,0,10,8,9,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step83869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83870⟩, True.intro⟩, step83871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83872⟩, step83873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24498 : Forces 14 118 11 [1,6,0,4,0,10,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45357⟩, True.intro⟩, step45358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45359⟩, step45360⟩, step45361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45362 : Forces 14 118 12 [1,6,0,4,0,0,8,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45363 : Forces 14 118 12 [1,6,11,4,0,0,8,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45364 : Forces 14 118 12 [1,6,0,4,11,0,8,9,10,0,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x36d9aa48a520528e4c8314418834518828c2),(536,p 0x36d9aa48a520528e4c831439882c518828c2),(178,p 0x1b6ca524529044731439882c518828c2)] ?_
  decide +kernel

theorem step45365 : Forces 14 118 12 [1,6,0,4,0,11,8,9,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45366 : Forces 14 118 12 [1,6,0,4,0,0,8,9,10,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step83874 : Forces 14 118 13 [1,6,0,4,0,0,8,9,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step83875 : Forces 14 118 13 [1,6,12,4,0,0,8,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83876 : Forces 14 118 13 [1,6,0,4,12,0,8,9,10,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159900 : Forces 14 118 15 [1,6,0,4,0,12,8,9,10,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159901 : Forces 14 118 15 [1,6,14,4,0,12,8,9,10,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173368 : Forces 14 118 16 [1,6,0,4,14,12,8,9,10,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173369 : Forces 14 118 16 [1,6,15,4,14,12,8,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step173370 : Forces 14 118 16 [1,6,0,4,14,12,8,9,10,15,11,2,3] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step159902 : Forces 14 118 15 [1,6,0,4,14,12,8,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step173368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159903 : Forces 14 118 15 [1,6,0,4,0,12,8,9,10,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131354 : Forces 14 118 14 [1,6,0,4,0,12,8,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step159900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159901⟩, True.intro⟩, step159902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83877 : Forces 14 118 13 [1,6,0,4,0,12,8,9,10,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131354
  decide +kernel

theorem step83878 : Forces 14 118 13 [1,6,0,4,0,0,8,9,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step45367 : Forces 14 118 12 [1,6,0,4,0,0,8,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step83874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83875⟩, True.intro⟩, step83876⟩, step83877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24499 : Forces 14 118 11 [1,6,0,4,0,0,8,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45363⟩, True.intro⟩, step45364⟩, step45365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45366⟩, step45367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24500 : Forces 14 118 11 [1,6,0,4,0,0,8,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step45368 : Forces 14 118 12 [1,6,0,4,0,0,8,9,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step45369 : Forces 14 118 12 [1,6,11,4,0,0,8,9,0,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45370 : Forces 14 118 12 [1,6,0,4,11,0,8,9,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45371 : Forces 14 118 12 [1,6,0,4,0,11,8,9,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step131355 : Forces 14 118 14 [1,6,0,4,0,0,8,9,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step131356 : Forces 14 118 14 [1,6,13,4,0,0,8,9,11,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step131357 : Forces 14 118 14 [1,6,0,4,13,0,8,9,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step159904 : Forces 14 118 15 [1,6,0,4,0,13,8,9,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159905 : Forces 14 118 15 [1,6,14,4,0,13,8,9,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step180477 : Forces 14 118 17 [1,6,0,4,14,13,8,9,11,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180478 : Forces 14 118 17 [1,6,16,4,14,13,8,9,11,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step180479 : Forces 14 118 17 [1,6,0,4,14,13,8,9,11,16,10,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173371 : Forces 14 118 16 [1,6,0,4,14,13,8,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step180477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159906 : Forces 14 118 15 [1,6,0,4,14,13,8,9,11,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173371
  decide +kernel

theorem step159907 : Forces 14 118 15 [1,6,0,4,0,13,8,9,11,14,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131358 : Forces 14 118 14 [1,6,0,4,0,13,8,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step159904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159905⟩, True.intro⟩, step159906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131359 : Forces 14 118 14 [1,6,0,4,0,0,8,9,11,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step83879 : Forces 14 118 13 [1,6,0,4,0,0,8,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step131355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131356⟩, True.intro⟩, step131357⟩, step131358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45372 : Forces 14 118 12 [1,6,0,4,0,0,8,9,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83879
  decide +kernel

theorem step45373 : Forces 14 118 12 [1,6,0,4,0,0,8,9,0,11,10,2,3] [] Required := by
  refine priced 9998 [(769,p 0xd94940949c89e39482c418820c2),(769,p 0xa94940949c89e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step24501 : Forces 14 118 11 [1,6,0,4,0,0,8,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45369⟩, True.intro⟩, step45370⟩, step45371⟩, True.intro⟩, True.intro⟩, step45372⟩, step45373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13075 : Forces 14 118 10 [1,6,0,4,0,0,8,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24496⟩, True.intro⟩, step24497⟩, step24498⟩, True.intro⟩, True.intro⟩, step24499⟩, step24500⟩, step24501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24502 : Forces 14 118 11 [1,6,0,4,0,0,8,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24503 : Forces 14 118 11 [1,6,10,4,0,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step24504 : Forces 14 118 11 [1,6,0,4,10,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step45374 : Forces 14 118 12 [1,6,0,4,0,10,8,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45375 : Forces 14 118 12 [1,6,11,4,0,10,8,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step45376 : Forces 14 118 12 [1,6,0,4,11,10,8,0,9,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step83880 : Forces 14 118 13 [1,6,0,4,0,10,8,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83881 : Forces 14 118 13 [1,6,12,4,0,10,8,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step83882 : Forces 14 118 13 [1,6,0,4,12,10,8,11,9,0,0,2,3] [] Required := by
  refine priced 10004 [(938,p 0x36d9aa48a520528e2c518828c2),(312,p 0xdaa529224418818c2),(625,p 0x5ad6)] ?_
  decide +kernel

theorem step83883 : Forces 14 118 13 [1,6,0,4,0,10,8,11,9,12,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad4356922394834518828c2),(435,p 0x366ad431691e39482c418820c2),(434,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step131360 : Forces 14 118 14 [1,6,0,4,0,10,8,11,9,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131361 : Forces 14 118 14 [1,6,13,4,0,10,8,11,9,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131362 : Forces 14 118 14 [1,6,0,4,13,10,8,11,9,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131363 : Forces 14 118 14 [1,6,0,4,0,10,8,11,9,13,12,2,3] [] Required := by
  refine priced 10001 [(556,p 0x22394834518828c2),(555,p 0x1e31482c518820c2)] ?_
  decide +kernel

theorem step83884 : Forces 14 118 13 [1,6,0,4,0,10,8,11,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step131360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131361⟩, True.intro⟩, step131362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45377 : Forces 14 118 12 [1,6,0,4,0,10,8,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step83880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83881⟩, True.intro⟩, step83882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83883⟩, step83884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45378 : Forces 14 118 12 [1,6,0,4,0,10,8,0,9,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad435692a520e25061e394834518828c2),(1,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83885 : Forces 14 118 13 [1,6,0,4,0,10,8,0,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83886 : Forces 14 118 13 [1,6,12,4,0,10,8,0,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83887 : Forces 14 118 13 [1,6,0,4,12,10,8,0,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159908 : Forces 14 118 15 [1,6,0,4,0,10,8,12,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159909 : Forces 14 118 15 [1,6,14,4,0,10,8,12,9,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step159910 : Forces 14 118 15 [1,6,0,4,14,10,8,12,9,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step159911 : Forces 14 118 15 [1,6,0,4,0,10,8,12,9,14,11,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step131364 : Forces 14 118 14 [1,6,0,4,0,10,8,12,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step159908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159909⟩, True.intro⟩, step159910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83888 : Forces 14 118 13 [1,6,0,4,0,10,8,12,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131364
  decide +kernel

theorem step83889 : Forces 14 118 13 [1,6,0,4,0,10,8,0,9,12,11,2,3] [] Required := by
  refine priced 10001 [(417,p 0x32520e250622414834518828c2),(416,p 0x2a4a0e25061e39482c418820c2),(417,p 0x264a0e21061a31482c418820c2)] ?_
  decide +kernel

theorem step45379 : Forces 14 118 12 [1,6,0,4,0,10,8,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step83885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83886⟩, True.intro⟩, step83887⟩, True.intro⟩, True.intro⟩, step83888⟩, True.intro⟩, step83889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24505 : Forces 14 118 11 [1,6,0,4,0,10,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45375⟩, True.intro⟩, step45376⟩, True.intro⟩, True.intro⟩, step45377⟩, True.intro⟩, step45378⟩, step45379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45380 : Forces 14 118 12 [1,6,0,4,0,0,8,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45381 : Forces 14 118 12 [1,6,11,4,0,0,8,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45382 : Forces 14 118 12 [1,6,0,4,11,0,8,10,9,0,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x36d9aa48a520528e4c8314418834518828c2),(536,p 0x36d9aa48a520528e4c831439882c518828c2),(178,p 0x1b6ca524529044731439882c518828c2)] ?_
  decide +kernel

theorem step45383 : Forces 14 118 12 [1,6,0,4,0,11,8,10,9,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45384 : Forces 14 118 12 [1,6,0,4,0,0,8,10,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step83890 : Forces 14 118 13 [1,6,0,4,0,0,8,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step83891 : Forces 14 118 13 [1,6,12,4,0,0,8,10,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83892 : Forces 14 118 13 [1,6,0,4,12,0,8,10,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159912 : Forces 14 118 15 [1,6,0,4,0,12,8,10,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159913 : Forces 14 118 15 [1,6,14,4,0,12,8,10,9,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step159914 : Forces 14 118 15 [1,6,0,4,14,12,8,10,9,0,11,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step159915 : Forces 14 118 15 [1,6,0,4,0,12,8,10,9,14,11,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step131365 : Forces 14 118 14 [1,6,0,4,0,12,8,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step159912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159913⟩, True.intro⟩, step159914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83893 : Forces 14 118 13 [1,6,0,4,0,12,8,10,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131365
  decide +kernel

theorem step83894 : Forces 14 118 13 [1,6,0,4,0,0,8,10,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step45385 : Forces 14 118 12 [1,6,0,4,0,0,8,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step83890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83891⟩, True.intro⟩, step83892⟩, step83893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24506 : Forces 14 118 11 [1,6,0,4,0,0,8,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45381⟩, True.intro⟩, step45382⟩, step45383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45384⟩, step45385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24507 : Forces 14 118 11 [1,6,0,4,0,0,8,0,9,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c99e394834518828c2),(370,p 0x6cd5a86ad254a41c99e39482c418820c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step45386 : Forces 14 118 12 [1,6,0,4,0,0,8,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step45387 : Forces 14 118 12 [1,6,11,4,0,0,8,0,9,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45388 : Forces 14 118 12 [1,6,0,4,11,0,8,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45389 : Forces 14 118 12 [1,6,0,4,0,11,8,0,9,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step131366 : Forces 14 118 14 [1,6,0,4,0,0,8,11,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step131367 : Forces 14 118 14 [1,6,13,4,0,0,8,11,9,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step131368 : Forces 14 118 14 [1,6,0,4,13,0,8,11,9,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step159916 : Forces 14 118 15 [1,6,0,4,0,13,8,11,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159917 : Forces 14 118 15 [1,6,14,4,0,13,8,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step180480 : Forces 14 118 17 [1,6,0,4,14,13,8,11,9,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180481 : Forces 14 118 17 [1,6,16,4,14,13,8,11,9,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step180482 : Forces 14 118 17 [1,6,0,4,14,13,8,11,9,16,10,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173372 : Forces 14 118 16 [1,6,0,4,14,13,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step180480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159918 : Forces 14 118 15 [1,6,0,4,14,13,8,11,9,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173372
  decide +kernel

theorem step159919 : Forces 14 118 15 [1,6,0,4,0,13,8,11,9,14,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131369 : Forces 14 118 14 [1,6,0,4,0,13,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step159916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159917⟩, True.intro⟩, step159918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131370 : Forces 14 118 14 [1,6,0,4,0,0,8,11,9,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step83895 : Forces 14 118 13 [1,6,0,4,0,0,8,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131367⟩, True.intro⟩, step131368⟩, step131369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45390 : Forces 14 118 12 [1,6,0,4,0,0,8,11,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83895
  decide +kernel

theorem step45391 : Forces 14 118 12 [1,6,0,4,0,0,8,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24508 : Forces 14 118 11 [1,6,0,4,0,0,8,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step45386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45387⟩, True.intro⟩, step45388⟩, step45389⟩, True.intro⟩, step45390⟩, True.intro⟩, step45391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13076 : Forces 14 118 10 [1,6,0,4,0,0,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24503⟩, True.intro⟩, step24504⟩, step24505⟩, True.intro⟩, step24506⟩, True.intro⟩, step24507⟩, step24508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13077 : Forces 14 118 10 [1,6,0,4,0,0,8,0,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step13078 : Forces 14 118 10 [1,6,0,4,0,0,8,0,0,0,9,2,3] [] Required := by
  refine priced 10003 [(159,p 0x6db54941c89e39482c518828c2),(635,p 0x6d954941c89e39482c418820c2),(635,p 0x6d54c941c89a314824418820c2),(317,p 0xaa6890838d2c529018c6),(952,p 0x1321081a294a),(477,p 0x264210)] ?_
  decide +kernel

theorem step6217 : Forces 14 118 9 [1,6,0,4,0,0,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13072⟩, True.intro⟩, step13073⟩, step13074⟩, True.intro⟩, step13075⟩, step13076⟩, step13077⟩, step13078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13079 : Forces 14 118 10 [1,6,0,4,0,0,0,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step13080 : Forces 14 118 10 [1,6,9,4,0,0,0,8,0,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0xdb6a94941344f18a40a51852882942),(3,p 0xdb6a94941344d14a40a51852882942),(1,p 0x1b6d529282689a2948),(1,p 0x6d54c94a089e314a),(2,p 0x154c94a089a294a)] ?_
  decide +kernel

theorem step13081 : Forces 14 118 10 [1,6,0,4,9,0,0,8,0,0,0,2,3] [] Required := by
  refine priced 9997 [(381,p 0xdb6d9894154c8314418834518828c2),(85,p 0xdb6c9494134c8314418834518828c2),(593,p 0xdb6c94941344831439882c518828c2),(127,p 0x6ad625291e318c)] ?_
  decide +kernel

end Pure14L118
