import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32818 : Forces 13 101 9 [1,3,0,6,0,0,0,5,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step32819 : Forces 13 101 9 [1,3,8,6,0,0,0,5,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step32820 : Forces 13 101 9 [1,3,0,6,8,0,0,5,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step70351 : Forces 13 101 10 [1,3,0,6,0,8,0,5,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70352 : Forces 13 101 10 [1,3,9,6,0,8,0,5,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step70353 : Forces 13 101 10 [1,3,0,6,9,8,0,5,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70354 : Forces 13 101 10 [1,3,0,6,0,8,9,5,7,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70355 : Forces 13 101 10 [1,3,0,6,0,8,0,5,7,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step127967 : Forces 13 101 11 [1,3,0,6,0,8,0,5,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step127968 : Forces 13 101 11 [1,3,10,6,0,8,0,5,7,0,9,2] [] Required := by
  refine priced 10000 [(370,p 0xc98a48c520992730f18a40c51862883142),(741,p 0x19294914a41320e61a3148),(741,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step127969 : Forces 13 101 11 [1,3,0,6,10,8,0,5,7,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step371480 : Forces 13 101 14 [1,3,0,6,0,8,10,5,7,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371481 : Forces 13 101 14 [1,3,13,6,0,8,10,5,7,0,9,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step371482 : Forces 13 101 14 [1,3,0,6,13,8,10,5,7,0,9,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371483 : Forces 13 101 14 [1,3,0,6,0,8,10,5,7,13,9,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step292937 : Forces 13 101 13 [1,3,0,6,0,8,10,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step371480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371481⟩, True.intro⟩, step371482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202414 : Forces 13 101 12 [1,3,0,6,0,8,10,5,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step292937
  decide +kernel

theorem step127970 : Forces 13 101 11 [1,3,0,6,0,8,10,5,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202414
  decide +kernel

theorem step127971 : Forces 13 101 11 [1,3,0,6,0,8,0,5,7,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step70356 : Forces 13 101 10 [1,3,0,6,0,8,0,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step127967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127968⟩, True.intro⟩, step127969⟩, True.intro⟩, step127970⟩, True.intro⟩, True.intro⟩, step127971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32821 : Forces 13 101 9 [1,3,0,6,0,8,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step70351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70352⟩, True.intro⟩, step70353⟩, True.intro⟩, step70354⟩, True.intro⟩, True.intro⟩, step70355⟩, step70356⟩, True.intro⟩
  decide +kernel

theorem step70357 : Forces 13 101 10 [1,3,0,6,0,0,8,5,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70358 : Forces 13 101 10 [1,3,9,6,0,0,8,5,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step70359 : Forces 13 101 10 [1,3,0,6,9,0,8,5,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step70360 : Forces 13 101 10 [1,3,0,6,0,9,8,5,7,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70361 : Forces 13 101 10 [1,3,0,6,0,0,8,5,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127972 : Forces 13 101 11 [1,3,0,6,0,0,8,5,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step127973 : Forces 13 101 11 [1,3,10,6,0,0,8,5,7,0,9,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step127974 : Forces 13 101 11 [1,3,0,6,10,0,8,5,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step415329 : Forces 13 101 15 [1,3,0,6,0,10,8,5,7,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415330 : Forces 13 101 15 [1,3,14,6,0,10,8,5,7,0,9,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step415331 : Forces 13 101 15 [1,3,0,6,14,10,8,5,7,0,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step415332 : Forces 13 101 15 [1,3,0,6,0,10,8,5,7,14,9,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step371484 : Forces 13 101 14 [1,3,0,6,0,10,8,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step415329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415330⟩, True.intro⟩, step415331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292938 : Forces 13 101 13 [1,3,0,6,0,10,8,5,7,0,9,2] [] Required := by
  refine advance 6 8 ?_ step371484
  decide +kernel

theorem step202415 : Forces 13 101 12 [1,3,0,6,0,10,8,5,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step292938
  decide +kernel

theorem step127975 : Forces 13 101 11 [1,3,0,6,0,10,8,5,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202415
  decide +kernel

theorem step127976 : Forces 13 101 11 [1,3,0,6,0,0,8,5,7,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step70362 : Forces 13 101 10 [1,3,0,6,0,0,8,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step127972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127973⟩, True.intro⟩, step127974⟩, step127975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32822 : Forces 13 101 9 [1,3,0,6,0,0,8,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step70357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70358⟩, True.intro⟩, step70359⟩, step70360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70361⟩, step70362⟩, True.intro⟩
  decide +kernel

theorem step32823 : Forces 13 101 9 [1,3,0,6,0,0,0,5,7,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step70363 : Forces 13 101 10 [1,3,0,6,0,0,0,5,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step70364 : Forces 13 101 10 [1,3,9,6,0,0,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step202416 : Forces 13 101 12 [1,3,0,6,9,0,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202417 : Forces 13 101 12 [1,3,11,6,9,0,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step371485 : Forces 13 101 14 [1,3,0,6,9,11,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step371486 : Forces 13 101 14 [1,3,13,6,9,11,0,5,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step371487 : Forces 13 101 14 [1,3,0,6,9,11,13,5,7,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step371488 : Forces 13 101 14 [1,3,0,6,9,11,0,5,7,13,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step292939 : Forces 13 101 13 [1,3,0,6,9,11,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371487⟩, True.intro⟩, True.intro⟩, step371488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202418 : Forces 13 101 12 [1,3,0,6,9,11,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292939
  decide +kernel

theorem step371489 : Forces 13 101 14 [1,3,0,6,9,0,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371490 : Forces 13 101 14 [1,3,13,6,9,0,11,5,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step371491 : Forces 13 101 14 [1,3,0,6,9,13,11,5,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371492 : Forces 13 101 14 [1,3,0,6,9,0,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step292940 : Forces 13 101 13 [1,3,0,6,9,0,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371490⟩, True.intro⟩, True.intro⟩, step371491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202419 : Forces 13 101 12 [1,3,0,6,9,0,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292940
  decide +kernel

theorem step202420 : Forces 13 101 12 [1,3,0,6,9,0,0,5,7,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step127977 : Forces 13 101 11 [1,3,0,6,9,0,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202417⟩, True.intro⟩, True.intro⟩, step202418⟩, step202419⟩, True.intro⟩, True.intro⟩, step202420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70365 : Forces 13 101 10 [1,3,0,6,9,0,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127977
  decide +kernel

theorem step202421 : Forces 13 101 12 [1,3,0,6,0,9,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step371493 : Forces 13 101 14 [1,3,11,6,0,9,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step371494 : Forces 13 101 14 [1,3,11,6,13,9,0,5,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step371495 : Forces 13 101 14 [1,3,11,6,0,9,13,5,7,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x1929491a2948),(1,p 0x294a162948)] ?_
  decide +kernel

theorem step371496 : Forces 13 101 14 [1,3,11,6,0,9,0,5,7,13,8,2] [] Required := by
  refine collision 0 4 9 11 21 ?_
  decide +kernel

theorem step292941 : Forces 13 101 13 [1,3,11,6,0,9,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371494⟩, True.intro⟩, step371495⟩, True.intro⟩, True.intro⟩, step371496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202422 : Forces 13 101 12 [1,3,11,6,0,9,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292941
  decide +kernel

theorem step371497 : Forces 13 101 14 [1,3,0,6,11,9,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step371498 : Forces 13 101 14 [1,3,13,6,11,9,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step415333 : Forces 13 101 15 [1,3,0,6,11,9,13,5,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415334 : Forces 13 101 15 [1,3,14,6,11,9,13,5,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415335 : Forces 13 101 15 [1,3,0,6,11,9,13,5,7,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step371499 : Forces 13 101 14 [1,3,0,6,11,9,13,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step415333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371500 : Forces 13 101 14 [1,3,0,6,11,9,0,5,7,13,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step292942 : Forces 13 101 13 [1,3,0,6,11,9,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371499⟩, True.intro⟩, True.intro⟩, step371500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202423 : Forces 13 101 12 [1,3,0,6,11,9,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292942
  decide +kernel

theorem step371501 : Forces 13 101 14 [1,3,0,6,0,9,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371502 : Forces 13 101 14 [1,3,13,6,0,9,11,5,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step415336 : Forces 13 101 15 [1,3,0,6,13,9,11,5,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415337 : Forces 13 101 15 [1,3,14,6,13,9,11,5,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step415338 : Forces 13 101 15 [1,3,0,6,13,9,11,5,7,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step371503 : Forces 13 101 14 [1,3,0,6,13,9,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step415336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371504 : Forces 13 101 14 [1,3,0,6,0,9,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step292943 : Forces 13 101 13 [1,3,0,6,0,9,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371502⟩, True.intro⟩, step371503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202424 : Forces 13 101 12 [1,3,0,6,0,9,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292943
  decide +kernel

theorem step202425 : Forces 13 101 12 [1,3,0,6,0,9,0,5,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step127978 : Forces 13 101 11 [1,3,0,6,0,9,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202422⟩, True.intro⟩, step202423⟩, True.intro⟩, step202424⟩, True.intro⟩, True.intro⟩, step202425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70366 : Forces 13 101 10 [1,3,0,6,0,9,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127978
  decide +kernel

theorem step202426 : Forces 13 101 12 [1,3,0,6,0,0,9,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202427 : Forces 13 101 12 [1,3,11,6,0,0,9,5,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step371505 : Forces 13 101 14 [1,3,0,6,11,0,9,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371506 : Forces 13 101 14 [1,3,13,6,11,0,9,5,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step436894 : Forces 13 101 16 [1,3,0,6,11,13,9,5,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436895 : Forces 13 101 16 [1,3,15,6,11,13,9,5,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step436896 : Forces 13 101 16 [1,3,0,6,11,13,9,5,7,15,8,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step415339 : Forces 13 101 15 [1,3,0,6,11,13,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step436894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371507 : Forces 13 101 14 [1,3,0,6,11,13,9,5,7,0,8,2] [] Required := by
  refine advance 6 8 ?_ step415339
  decide +kernel

theorem step371508 : Forces 13 101 14 [1,3,0,6,11,0,9,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step292944 : Forces 13 101 13 [1,3,0,6,11,0,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371506⟩, True.intro⟩, True.intro⟩, step371507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202428 : Forces 13 101 12 [1,3,0,6,11,0,9,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292944
  decide +kernel

theorem step371509 : Forces 13 101 14 [1,3,0,6,0,11,9,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371510 : Forces 13 101 14 [1,3,13,6,0,11,9,5,7,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x1929491a2948),(1,p 0x294a162948)] ?_
  decide +kernel

theorem step436897 : Forces 13 101 16 [1,3,0,6,13,11,9,5,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436898 : Forces 13 101 16 [1,3,15,6,13,11,9,5,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step436899 : Forces 13 101 16 [1,3,0,6,13,11,9,5,7,15,8,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step415340 : Forces 13 101 15 [1,3,0,6,13,11,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step436897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371511 : Forces 13 101 14 [1,3,0,6,13,11,9,5,7,0,8,2] [] Required := by
  refine advance 6 8 ?_ step415340
  decide +kernel

theorem step371512 : Forces 13 101 14 [1,3,0,6,0,11,9,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step292945 : Forces 13 101 13 [1,3,0,6,0,11,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371510⟩, True.intro⟩, step371511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202429 : Forces 13 101 12 [1,3,0,6,0,11,9,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step292945
  decide +kernel

theorem step202430 : Forces 13 101 12 [1,3,0,6,0,0,9,5,7,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step127979 : Forces 13 101 11 [1,3,0,6,0,0,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202427⟩, True.intro⟩, step202428⟩, step202429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70367 : Forces 13 101 10 [1,3,0,6,0,0,9,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127979
  decide +kernel

theorem step70368 : Forces 13 101 10 [1,3,0,6,0,0,0,5,7,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step32824 : Forces 13 101 9 [1,3,0,6,0,0,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step70363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70364⟩, True.intro⟩, step70365⟩, step70366⟩, step70367⟩, True.intro⟩, True.intro⟩, step70368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14584 : Forces 13 101 8 [1,3,0,6,0,0,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step32818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32819⟩, True.intro⟩, step32820⟩, step32821⟩, step32822⟩, True.intro⟩, True.intro⟩, step32823⟩, step32824⟩, True.intro⟩
  decide +kernel

theorem step32825 : Forces 13 101 9 [1,3,0,6,0,0,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step32826 : Forces 13 101 9 [1,3,8,6,0,0,0,5,0,7,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step70369 : Forces 13 101 10 [1,3,0,6,8,0,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70370 : Forces 13 101 10 [1,3,9,6,8,0,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step127980 : Forces 13 101 11 [1,3,0,6,8,9,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127981 : Forces 13 101 11 [1,3,10,6,8,9,0,5,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step127982 : Forces 13 101 11 [1,3,0,6,8,9,10,5,0,7,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127983 : Forces 13 101 11 [1,3,0,6,8,9,0,5,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step127984 : Forces 13 101 11 [1,3,0,6,8,9,0,5,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step70371 : Forces 13 101 10 [1,3,0,6,8,9,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step127980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127982⟩, True.intro⟩, step127983⟩, True.intro⟩, step127984⟩, True.intro⟩
  decide +kernel

theorem step70372 : Forces 13 101 10 [1,3,0,6,8,0,9,5,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step70373 : Forces 13 101 10 [1,3,0,6,8,0,0,5,9,7,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step127985 : Forces 13 101 11 [1,3,0,6,8,0,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step127986 : Forces 13 101 11 [1,3,10,6,8,0,0,5,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step127987 : Forces 13 101 11 [1,3,0,6,8,10,0,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step292946 : Forces 13 101 13 [1,3,0,6,8,0,10,5,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292947 : Forces 13 101 13 [1,3,12,6,8,0,10,5,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step371513 : Forces 13 101 14 [1,3,0,6,8,12,10,5,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371514 : Forces 13 101 14 [1,3,13,6,8,12,10,5,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371515 : Forces 13 101 14 [1,3,0,6,8,12,10,5,13,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step292948 : Forces 13 101 13 [1,3,0,6,8,12,10,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step371513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292949 : Forces 13 101 13 [1,3,0,6,8,0,10,5,12,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202431 : Forces 13 101 12 [1,3,0,6,8,0,10,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step292946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292947⟩, True.intro⟩, True.intro⟩, step292948⟩, True.intro⟩, True.intro⟩, step292949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127988 : Forces 13 101 11 [1,3,0,6,8,0,10,5,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step202431
  decide +kernel

theorem step127989 : Forces 13 101 11 [1,3,0,6,8,0,0,5,10,7,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step70374 : Forces 13 101 10 [1,3,0,6,8,0,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step127985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127986⟩, True.intro⟩, True.intro⟩, step127987⟩, step127988⟩, True.intro⟩, step127989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32827 : Forces 13 101 9 [1,3,0,6,8,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70370⟩, True.intro⟩, True.intro⟩, step70371⟩, step70372⟩, True.intro⟩, step70373⟩, True.intro⟩, step70374⟩, True.intro⟩
  decide +kernel

theorem step70375 : Forces 13 101 10 [1,3,0,6,0,8,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70376 : Forces 13 101 10 [1,3,9,6,0,8,0,5,0,7,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step127990 : Forces 13 101 11 [1,3,0,6,9,8,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127991 : Forces 13 101 11 [1,3,10,6,9,8,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step127992 : Forces 13 101 11 [1,3,0,6,9,8,10,5,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step127993 : Forces 13 101 11 [1,3,0,6,9,8,0,5,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step127994 : Forces 13 101 11 [1,3,0,6,9,8,0,5,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step70377 : Forces 13 101 10 [1,3,0,6,9,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step127990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127992⟩, True.intro⟩, step127993⟩, True.intro⟩, step127994⟩, True.intro⟩
  decide +kernel

theorem step127995 : Forces 13 101 11 [1,3,0,6,0,8,9,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127996 : Forces 13 101 11 [1,3,10,6,0,8,9,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step202432 : Forces 13 101 12 [1,3,0,6,10,8,9,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step202433 : Forces 13 101 12 [1,3,11,6,10,8,9,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202434 : Forces 13 101 12 [1,3,0,6,10,8,9,5,11,7,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step202435 : Forces 13 101 12 [1,3,0,6,10,8,9,5,0,7,11,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step127997 : Forces 13 101 11 [1,3,0,6,10,8,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202434⟩, True.intro⟩, step202435⟩, True.intro⟩
  decide +kernel

theorem step127998 : Forces 13 101 11 [1,3,0,6,0,8,9,5,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step127999 : Forces 13 101 11 [1,3,0,6,0,8,9,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step70378 : Forces 13 101 10 [1,3,0,6,0,8,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step127995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127996⟩, True.intro⟩, step127997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127998⟩, True.intro⟩, step127999⟩, True.intro⟩
  decide +kernel

theorem step70379 : Forces 13 101 10 [1,3,0,6,0,8,0,5,9,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step128000 : Forces 13 101 11 [1,3,0,6,0,8,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128001 : Forces 13 101 11 [1,3,10,6,0,8,0,5,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step128002 : Forces 13 101 11 [1,3,0,6,10,8,0,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step128003 : Forces 13 101 11 [1,3,0,6,0,8,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step128004 : Forces 13 101 11 [1,3,0,6,0,8,0,5,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70380 : Forces 13 101 10 [1,3,0,6,0,8,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128001⟩, True.intro⟩, step128002⟩, True.intro⟩, step128003⟩, True.intro⟩, step128004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32828 : Forces 13 101 9 [1,3,0,6,0,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70376⟩, True.intro⟩, step70377⟩, True.intro⟩, step70378⟩, True.intro⟩, step70379⟩, True.intro⟩, step70380⟩, True.intro⟩
  decide +kernel

theorem step70381 : Forces 13 101 10 [1,3,0,6,0,0,8,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70382 : Forces 13 101 10 [1,3,9,6,0,0,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step128005 : Forces 13 101 11 [1,3,0,6,9,0,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128006 : Forces 13 101 11 [1,3,10,6,9,0,8,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202436 : Forces 13 101 12 [1,3,0,6,9,10,8,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step202437 : Forces 13 101 12 [1,3,11,6,9,10,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step202438 : Forces 13 101 12 [1,3,0,6,9,10,8,5,11,7,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step202439 : Forces 13 101 12 [1,3,0,6,9,10,8,5,0,7,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128007 : Forces 13 101 11 [1,3,0,6,9,10,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202438⟩, True.intro⟩, step202439⟩, True.intro⟩
  decide +kernel

theorem step128008 : Forces 13 101 11 [1,3,0,6,9,0,8,5,10,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step202440 : Forces 13 101 12 [1,3,0,6,9,0,8,5,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202441 : Forces 13 101 12 [1,3,11,6,9,0,8,5,0,7,10,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step202442 : Forces 13 101 12 [1,3,0,6,9,11,8,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202443 : Forces 13 101 12 [1,3,0,6,9,0,8,5,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step128009 : Forces 13 101 11 [1,3,0,6,9,0,8,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step202440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202441⟩, True.intro⟩, True.intro⟩, step202442⟩, True.intro⟩, True.intro⟩, step202443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70383 : Forces 13 101 10 [1,3,0,6,9,0,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128006⟩, True.intro⟩, True.intro⟩, step128007⟩, True.intro⟩, True.intro⟩, step128008⟩, True.intro⟩, step128009⟩, True.intro⟩
  decide +kernel

theorem step128010 : Forces 13 101 11 [1,3,0,6,0,9,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128011 : Forces 13 101 11 [1,3,10,6,0,9,8,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202444 : Forces 13 101 12 [1,3,0,6,10,9,8,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step202445 : Forces 13 101 12 [1,3,11,6,10,9,8,5,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step202446 : Forces 13 101 12 [1,3,0,6,10,9,8,5,11,7,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step202447 : Forces 13 101 12 [1,3,0,6,10,9,8,5,0,7,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128012 : Forces 13 101 11 [1,3,0,6,10,9,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202446⟩, True.intro⟩, step202447⟩, True.intro⟩
  decide +kernel

theorem step128013 : Forces 13 101 11 [1,3,0,6,0,9,8,5,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128014 : Forces 13 101 11 [1,3,0,6,0,9,8,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step70384 : Forces 13 101 10 [1,3,0,6,0,9,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128011⟩, True.intro⟩, step128012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128013⟩, True.intro⟩, step128014⟩, True.intro⟩
  decide +kernel

theorem step70385 : Forces 13 101 10 [1,3,0,6,0,0,8,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step128015 : Forces 13 101 11 [1,3,0,6,0,0,8,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128016 : Forces 13 101 11 [1,3,10,6,0,0,8,5,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step128017 : Forces 13 101 11 [1,3,0,6,10,0,8,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step128018 : Forces 13 101 11 [1,3,0,6,0,10,8,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step128019 : Forces 13 101 11 [1,3,0,6,0,0,8,5,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step70386 : Forces 13 101 10 [1,3,0,6,0,0,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128016⟩, True.intro⟩, step128017⟩, step128018⟩, True.intro⟩, True.intro⟩, step128019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32829 : Forces 13 101 9 [1,3,0,6,0,0,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70382⟩, True.intro⟩, step70383⟩, step70384⟩, True.intro⟩, True.intro⟩, step70385⟩, True.intro⟩, step70386⟩, True.intro⟩
  decide +kernel

theorem step32830 : Forces 13 101 9 [1,3,0,6,0,0,0,5,8,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step70387 : Forces 13 101 10 [1,3,0,6,0,0,0,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step70388 : Forces 13 101 10 [1,3,9,6,0,0,0,5,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step70389 : Forces 13 101 10 [1,3,0,6,9,0,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step202448 : Forces 13 101 12 [1,3,0,6,0,9,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202449 : Forces 13 101 12 [1,3,11,6,0,9,0,5,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step202450 : Forces 13 101 12 [1,3,0,6,11,9,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step292950 : Forces 13 101 13 [1,3,0,6,0,9,11,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step292951 : Forces 13 101 13 [1,3,12,6,0,9,11,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371516 : Forces 13 101 14 [1,3,0,6,12,9,11,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371517 : Forces 13 101 14 [1,3,13,6,12,9,11,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371518 : Forces 13 101 14 [1,3,0,6,12,9,11,5,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step292952 : Forces 13 101 13 [1,3,0,6,12,9,11,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step371516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292953 : Forces 13 101 13 [1,3,0,6,0,9,11,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202451 : Forces 13 101 12 [1,3,0,6,0,9,11,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step292950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292951⟩, True.intro⟩, step292952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202452 : Forces 13 101 12 [1,3,0,6,0,9,0,5,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128020 : Forces 13 101 11 [1,3,0,6,0,9,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step202448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202449⟩, True.intro⟩, step202450⟩, True.intro⟩, step202451⟩, True.intro⟩, step202452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70390 : Forces 13 101 10 [1,3,0,6,0,9,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128020
  decide +kernel

theorem step202453 : Forces 13 101 12 [1,3,0,6,0,0,9,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step202454 : Forces 13 101 12 [1,3,11,6,0,0,9,5,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step202455 : Forces 13 101 12 [1,3,0,6,11,0,9,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step292954 : Forces 13 101 13 [1,3,0,6,0,11,9,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step292955 : Forces 13 101 13 [1,3,12,6,0,11,9,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371519 : Forces 13 101 14 [1,3,0,6,12,11,9,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371520 : Forces 13 101 14 [1,3,13,6,12,11,9,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371521 : Forces 13 101 14 [1,3,0,6,12,11,9,5,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step292956 : Forces 13 101 13 [1,3,0,6,12,11,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step371519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292957 : Forces 13 101 13 [1,3,0,6,0,11,9,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202456 : Forces 13 101 12 [1,3,0,6,0,11,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step292954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292955⟩, True.intro⟩, step292956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202457 : Forces 13 101 12 [1,3,0,6,0,0,9,5,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128021 : Forces 13 101 11 [1,3,0,6,0,0,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step202453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202454⟩, True.intro⟩, step202455⟩, step202456⟩, True.intro⟩, True.intro⟩, step202457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70391 : Forces 13 101 10 [1,3,0,6,0,0,9,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128021
  decide +kernel

theorem step70392 : Forces 13 101 10 [1,3,0,6,0,0,0,5,9,7,8,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step32831 : Forces 13 101 9 [1,3,0,6,0,0,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step70387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70388⟩, True.intro⟩, step70389⟩, step70390⟩, step70391⟩, True.intro⟩, step70392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14585 : Forces 13 101 8 [1,3,0,6,0,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step32825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32826⟩, True.intro⟩, step32827⟩, step32828⟩, step32829⟩, True.intro⟩, step32830⟩, True.intro⟩, step32831⟩, True.intro⟩
  decide +kernel

end Pure13L101
