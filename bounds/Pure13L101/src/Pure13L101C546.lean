import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62775 : Forces 13 101 10 [1,3,0,0,6,8,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step62776 : Forces 13 101 10 [1,3,9,0,6,8,0,0,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step116014 : Forces 13 101 11 [1,3,0,9,6,8,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step116015 : Forces 13 101 11 [1,3,10,9,6,8,0,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184538 : Forces 13 101 12 [1,3,0,9,6,8,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184539 : Forces 13 101 12 [1,3,11,9,6,8,10,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step272368 : Forces 13 101 13 [1,3,0,9,6,8,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272369 : Forces 13 101 13 [1,3,12,9,6,8,10,11,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step272370 : Forces 13 101 13 [1,3,0,9,6,8,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272371 : Forces 13 101 13 [1,3,0,9,6,8,10,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184540 : Forces 13 101 12 [1,3,0,9,6,8,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272370⟩, step272371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272372 : Forces 13 101 13 [1,3,0,9,6,8,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272373 : Forces 13 101 13 [1,3,12,9,6,8,10,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step272374 : Forces 13 101 13 [1,3,0,9,6,8,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step272375 : Forces 13 101 13 [1,3,0,9,6,8,10,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184541 : Forces 13 101 12 [1,3,0,9,6,8,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272374⟩, True.intro⟩, step272375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184542 : Forces 13 101 12 [1,3,0,9,6,8,10,0,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116016 : Forces 13 101 11 [1,3,0,9,6,8,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184540⟩, step184541⟩, step184542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184543 : Forces 13 101 12 [1,3,0,9,6,8,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184544 : Forces 13 101 12 [1,3,11,9,6,8,0,10,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272376 : Forces 13 101 13 [1,3,0,9,6,8,11,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272377 : Forces 13 101 13 [1,3,12,9,6,8,11,10,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step359809 : Forces 13 101 14 [1,3,0,9,6,8,11,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359810 : Forces 13 101 14 [1,3,13,9,6,8,11,10,12,0,2,5] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step359811 : Forces 13 101 14 [1,3,0,9,6,8,11,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272378 : Forces 13 101 13 [1,3,0,9,6,8,11,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272379 : Forces 13 101 13 [1,3,0,9,6,8,11,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184545 : Forces 13 101 12 [1,3,0,9,6,8,11,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step272376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272378⟩, step272379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272380 : Forces 13 101 13 [1,3,0,9,6,8,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272381 : Forces 13 101 13 [1,3,12,9,6,8,0,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step359812 : Forces 13 101 14 [1,3,0,9,6,8,12,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359813 : Forces 13 101 14 [1,3,13,9,6,8,12,10,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step359814 : Forces 13 101 14 [1,3,0,9,6,8,12,10,11,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272382 : Forces 13 101 13 [1,3,0,9,6,8,12,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step359812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272383 : Forces 13 101 13 [1,3,0,9,6,8,0,10,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184546 : Forces 13 101 12 [1,3,0,9,6,8,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272382⟩, True.intro⟩, True.intro⟩, step272383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272384 : Forces 13 101 13 [1,3,0,9,6,8,0,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272385 : Forces 13 101 13 [1,3,12,9,6,8,0,10,0,11,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step445325 : Forces 13 101 17 [1,3,0,9,6,8,12,10,0,11,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445326 : Forces 13 101 17 [1,3,16,9,6,8,12,10,0,11,2,5] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step445327 : Forces 13 101 17 [1,3,0,9,6,8,12,10,16,11,2,5] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step434548 : Forces 13 101 16 [1,3,0,9,6,8,12,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step445325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409452 : Forces 13 101 15 [1,3,0,9,6,8,12,10,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step434548
  decide +kernel

theorem step359815 : Forces 13 101 14 [1,3,0,9,6,8,12,10,0,11,2,5] [] Required := by
  refine advance 4 6 ?_ step409452
  decide +kernel

theorem step272386 : Forces 13 101 13 [1,3,0,9,6,8,12,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359815
  decide +kernel

theorem step272387 : Forces 13 101 13 [1,3,0,9,6,8,0,10,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184547 : Forces 13 101 12 [1,3,0,9,6,8,0,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step272384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272386⟩, True.intro⟩, step272387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116017 : Forces 13 101 11 [1,3,0,9,6,8,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184545⟩, True.intro⟩, step184546⟩, step184547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184548 : Forces 13 101 12 [1,3,0,9,6,8,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184549 : Forces 13 101 12 [1,3,11,9,6,8,0,0,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272388 : Forces 13 101 13 [1,3,0,9,6,8,11,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272389 : Forces 13 101 13 [1,3,12,9,6,8,11,0,10,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step272390 : Forces 13 101 13 [1,3,0,9,6,8,11,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step272391 : Forces 13 101 13 [1,3,0,9,6,8,11,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184550 : Forces 13 101 12 [1,3,0,9,6,8,11,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step272388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272390⟩, True.intro⟩, step272391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272392 : Forces 13 101 13 [1,3,0,9,6,8,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272393 : Forces 13 101 13 [1,3,12,9,6,8,0,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step272394 : Forces 13 101 13 [1,3,0,9,6,8,12,11,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step272395 : Forces 13 101 13 [1,3,0,9,6,8,0,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184551 : Forces 13 101 12 [1,3,0,9,6,8,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272394⟩, True.intro⟩, True.intro⟩, step272395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184552 : Forces 13 101 12 [1,3,0,9,6,8,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step116018 : Forces 13 101 11 [1,3,0,9,6,8,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184550⟩, step184551⟩, True.intro⟩, step184552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116019 : Forces 13 101 11 [1,3,0,9,6,8,0,0,0,10,2,5] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step62777 : Forces 13 101 10 [1,3,0,9,6,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116016⟩, step116017⟩, step116018⟩, step116019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116020 : Forces 13 101 11 [1,3,0,0,6,8,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step116021 : Forces 13 101 11 [1,3,10,0,6,8,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184553 : Forces 13 101 12 [1,3,0,10,6,8,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184554 : Forces 13 101 12 [1,3,11,10,6,8,9,0,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272396 : Forces 13 101 13 [1,3,0,10,6,8,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272397 : Forces 13 101 13 [1,3,12,10,6,8,9,11,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step272398 : Forces 13 101 13 [1,3,0,10,6,8,9,11,12,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step272399 : Forces 13 101 13 [1,3,0,10,6,8,9,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184555 : Forces 13 101 12 [1,3,0,10,6,8,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272398⟩, step272399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272400 : Forces 13 101 13 [1,3,0,10,6,8,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272401 : Forces 13 101 13 [1,3,12,10,6,8,9,0,11,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step272402 : Forces 13 101 13 [1,3,0,10,6,8,9,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step272403 : Forces 13 101 13 [1,3,0,10,6,8,9,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184556 : Forces 13 101 12 [1,3,0,10,6,8,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272402⟩, True.intro⟩, step272403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184557 : Forces 13 101 12 [1,3,0,10,6,8,9,0,0,11,2,5] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step116022 : Forces 13 101 11 [1,3,0,10,6,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184555⟩, step184556⟩, step184557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184558 : Forces 13 101 12 [1,3,0,0,6,8,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step184559 : Forces 13 101 12 [1,3,11,0,6,8,9,10,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184560 : Forces 13 101 12 [1,3,0,11,6,8,9,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272404 : Forces 13 101 13 [1,3,0,0,6,8,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359816 : Forces 13 101 14 [1,3,12,0,6,8,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359817 : Forces 13 101 14 [1,3,12,13,6,8,9,10,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step359818 : Forces 13 101 14 [1,3,12,0,6,8,9,10,11,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step272405 : Forces 13 101 13 [1,3,12,0,6,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step359816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359819 : Forces 13 101 14 [1,3,0,12,6,8,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359820 : Forces 13 101 14 [1,3,13,12,6,8,9,10,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step359821 : Forces 13 101 14 [1,3,0,12,6,8,9,10,11,13,2,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step272406 : Forces 13 101 13 [1,3,0,12,6,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step359819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272407 : Forces 13 101 13 [1,3,0,0,6,8,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184561 : Forces 13 101 12 [1,3,0,0,6,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272405⟩, step272406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272408 : Forces 13 101 13 [1,3,0,0,6,8,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step272409 : Forces 13 101 13 [1,3,12,0,6,8,9,10,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0xa4a42908)] ?_
  decide +kernel

theorem step272410 : Forces 13 101 13 [1,3,0,12,6,8,9,10,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step272411 : Forces 13 101 13 [1,3,0,0,6,8,9,10,12,11,2,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step184562 : Forces 13 101 12 [1,3,0,0,6,8,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step272408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272409⟩, step272410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116023 : Forces 13 101 11 [1,3,0,0,6,8,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184559⟩, step184560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184561⟩, step184562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184563 : Forces 13 101 12 [1,3,0,0,6,8,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step184564 : Forces 13 101 12 [1,3,11,0,6,8,9,0,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184565 : Forces 13 101 12 [1,3,0,11,6,8,9,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272412 : Forces 13 101 13 [1,3,0,0,6,8,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359822 : Forces 13 101 14 [1,3,12,0,6,8,9,11,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359823 : Forces 13 101 14 [1,3,12,13,6,8,9,11,10,0,2,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step359824 : Forces 13 101 14 [1,3,12,0,6,8,9,11,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272413 : Forces 13 101 13 [1,3,12,0,6,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step359822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359825 : Forces 13 101 14 [1,3,0,12,6,8,9,11,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359826 : Forces 13 101 14 [1,3,13,12,6,8,9,11,10,0,2,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step359827 : Forces 13 101 14 [1,3,0,12,6,8,9,11,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272414 : Forces 13 101 13 [1,3,0,12,6,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step359825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272415 : Forces 13 101 13 [1,3,0,0,6,8,9,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184566 : Forces 13 101 12 [1,3,0,0,6,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272413⟩, step272414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184567 : Forces 13 101 12 [1,3,0,0,6,8,9,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step116024 : Forces 13 101 11 [1,3,0,0,6,8,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184564⟩, step184565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184566⟩, True.intro⟩, step184567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116025 : Forces 13 101 11 [1,3,0,0,6,8,9,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62778 : Forces 13 101 10 [1,3,0,0,6,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116021⟩, step116022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116023⟩, step116024⟩, step116025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116026 : Forces 13 101 11 [1,3,0,0,6,8,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step116027 : Forces 13 101 11 [1,3,10,0,6,8,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184568 : Forces 13 101 12 [1,3,0,10,6,8,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184569 : Forces 13 101 12 [1,3,11,10,6,8,0,9,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272416 : Forces 13 101 13 [1,3,0,10,6,8,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272417 : Forces 13 101 13 [1,3,12,10,6,8,11,9,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step359828 : Forces 13 101 14 [1,3,0,10,6,8,11,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359829 : Forces 13 101 14 [1,3,13,10,6,8,11,9,12,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step359830 : Forces 13 101 14 [1,3,0,10,6,8,11,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272418 : Forces 13 101 13 [1,3,0,10,6,8,11,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step359828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272419 : Forces 13 101 13 [1,3,0,10,6,8,11,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184570 : Forces 13 101 12 [1,3,0,10,6,8,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272418⟩, step272419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272420 : Forces 13 101 13 [1,3,0,10,6,8,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272421 : Forces 13 101 13 [1,3,12,10,6,8,0,9,11,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step272422 : Forces 13 101 13 [1,3,0,10,6,8,12,9,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272423 : Forces 13 101 13 [1,3,0,10,6,8,0,9,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184571 : Forces 13 101 12 [1,3,0,10,6,8,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272422⟩, True.intro⟩, True.intro⟩, step272423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272424 : Forces 13 101 13 [1,3,0,10,6,8,0,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272425 : Forces 13 101 13 [1,3,12,10,6,8,0,9,0,11,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step434549 : Forces 13 101 16 [1,3,0,10,6,8,12,9,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434550 : Forces 13 101 16 [1,3,15,10,6,8,12,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434551 : Forces 13 101 16 [1,3,0,10,6,8,12,9,15,11,2,5] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step409453 : Forces 13 101 15 [1,3,0,10,6,8,12,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step434549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359831 : Forces 13 101 14 [1,3,0,10,6,8,12,9,0,11,2,5] [] Required := by
  refine advance 4 6 ?_ step409453
  decide +kernel

theorem step272426 : Forces 13 101 13 [1,3,0,10,6,8,12,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359831
  decide +kernel

theorem step434552 : Forces 13 101 16 [1,3,0,10,6,8,0,9,12,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step434553 : Forces 13 101 16 [1,3,15,10,6,8,0,9,12,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434554 : Forces 13 101 16 [1,3,0,10,6,8,15,9,12,11,2,5] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step409454 : Forces 13 101 15 [1,3,0,10,6,8,0,9,12,11,2,5] [] Required := by
  refine splitGap ?_ step434552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359832 : Forces 13 101 14 [1,3,0,10,6,8,0,9,12,11,2,5] [] Required := by
  refine advance 4 6 ?_ step409454
  decide +kernel

theorem step272427 : Forces 13 101 13 [1,3,0,10,6,8,0,9,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359832
  decide +kernel

theorem step184572 : Forces 13 101 12 [1,3,0,10,6,8,0,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step272424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272426⟩, True.intro⟩, step272427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116028 : Forces 13 101 11 [1,3,0,10,6,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184570⟩, True.intro⟩, step184571⟩, step184572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184573 : Forces 13 101 12 [1,3,0,0,6,8,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step184574 : Forces 13 101 12 [1,3,11,0,6,8,10,9,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272428 : Forces 13 101 13 [1,3,0,11,6,8,10,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272429 : Forces 13 101 13 [1,3,12,11,6,8,10,9,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step359833 : Forces 13 101 14 [1,3,0,11,6,8,10,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359834 : Forces 13 101 14 [1,3,13,11,6,8,10,9,12,0,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step359835 : Forces 13 101 14 [1,3,0,11,6,8,10,9,12,13,2,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step272430 : Forces 13 101 13 [1,3,0,11,6,8,10,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step359833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272431 : Forces 13 101 13 [1,3,0,11,6,8,10,9,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184575 : Forces 13 101 12 [1,3,0,11,6,8,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272430⟩, step272431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272432 : Forces 13 101 13 [1,3,0,0,6,8,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359836 : Forces 13 101 14 [1,3,12,0,6,8,10,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359837 : Forces 13 101 14 [1,3,12,13,6,8,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step359838 : Forces 13 101 14 [1,3,12,0,6,8,10,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272433 : Forces 13 101 13 [1,3,12,0,6,8,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step359836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272434 : Forces 13 101 13 [1,3,0,12,6,8,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step272435 : Forces 13 101 13 [1,3,0,0,6,8,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184576 : Forces 13 101 12 [1,3,0,0,6,8,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272433⟩, step272434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184577 : Forces 13 101 12 [1,3,0,0,6,8,10,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116029 : Forces 13 101 11 [1,3,0,0,6,8,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184574⟩, step184575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184576⟩, step184577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184578 : Forces 13 101 12 [1,3,0,0,6,8,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184579 : Forces 13 101 12 [1,3,11,0,6,8,0,9,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272436 : Forces 13 101 13 [1,3,0,11,6,8,0,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272437 : Forces 13 101 13 [1,3,12,11,6,8,0,9,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step359839 : Forces 13 101 14 [1,3,0,11,6,8,12,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359840 : Forces 13 101 14 [1,3,13,11,6,8,12,9,10,0,2,5] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step359841 : Forces 13 101 14 [1,3,0,11,6,8,12,9,10,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272438 : Forces 13 101 13 [1,3,0,11,6,8,12,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step359839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272439 : Forces 13 101 13 [1,3,0,11,6,8,0,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184580 : Forces 13 101 12 [1,3,0,11,6,8,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step272436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272438⟩, True.intro⟩, True.intro⟩, step272439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184581 : Forces 13 101 12 [1,3,0,0,6,8,11,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step272440 : Forces 13 101 13 [1,3,0,0,6,8,0,9,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step272441 : Forces 13 101 13 [1,3,12,0,6,8,0,9,10,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step272442 : Forces 13 101 13 [1,3,0,12,6,8,0,9,10,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step272443 : Forces 13 101 13 [1,3,0,0,6,8,12,9,10,11,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step184582 : Forces 13 101 12 [1,3,0,0,6,8,0,9,10,11,2,5] [] Required := by
  refine splitGap ?_ step272440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272441⟩, step272442⟩, True.intro⟩, True.intro⟩, step272443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116030 : Forces 13 101 11 [1,3,0,0,6,8,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184579⟩, step184580⟩, True.intro⟩, True.intro⟩, step184581⟩, True.intro⟩, True.intro⟩, step184582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184583 : Forces 13 101 12 [1,3,0,0,6,8,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step184584 : Forces 13 101 12 [1,3,11,0,6,8,0,9,0,10,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step184585 : Forces 13 101 12 [1,3,0,11,6,8,0,9,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step359842 : Forces 13 101 14 [1,3,0,0,6,8,11,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step359843 : Forces 13 101 14 [1,3,13,0,6,8,11,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359844 : Forces 13 101 14 [1,3,0,13,6,8,11,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step359845 : Forces 13 101 14 [1,3,0,0,6,8,11,9,13,10,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step272444 : Forces 13 101 13 [1,3,0,0,6,8,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step359842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359843⟩, step359844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184586 : Forces 13 101 12 [1,3,0,0,6,8,11,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272444
  decide +kernel

theorem step359846 : Forces 13 101 14 [1,3,0,0,6,8,0,9,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step359847 : Forces 13 101 14 [1,3,13,0,6,8,0,9,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434555 : Forces 13 101 16 [1,3,0,13,6,8,0,9,11,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step434556 : Forces 13 101 16 [1,3,15,13,6,8,0,9,11,10,2,5] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step434557 : Forces 13 101 16 [1,3,0,13,6,8,15,9,11,10,2,5] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step409455 : Forces 13 101 15 [1,3,0,13,6,8,0,9,11,10,2,5] [] Required := by
  refine splitGap ?_ step434555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359848 : Forces 13 101 14 [1,3,0,13,6,8,0,9,11,10,2,5] [] Required := by
  refine advance 4 6 ?_ step409455
  decide +kernel

theorem step359849 : Forces 13 101 14 [1,3,0,0,6,8,13,9,11,10,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step272445 : Forces 13 101 13 [1,3,0,0,6,8,0,9,11,10,2,5] [] Required := by
  refine splitGap ?_ step359846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359847⟩, step359848⟩, True.intro⟩, True.intro⟩, step359849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184587 : Forces 13 101 12 [1,3,0,0,6,8,0,9,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272445
  decide +kernel

theorem step116031 : Forces 13 101 11 [1,3,0,0,6,8,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step184583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184584⟩, step184585⟩, True.intro⟩, True.intro⟩, step184586⟩, True.intro⟩, step184587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62779 : Forces 13 101 10 [1,3,0,0,6,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116027⟩, step116028⟩, True.intro⟩, True.intro⟩, step116029⟩, True.intro⟩, step116030⟩, step116031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116032 : Forces 13 101 11 [1,3,0,0,6,8,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step116033 : Forces 13 101 11 [1,3,10,0,6,8,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step184588 : Forces 13 101 12 [1,3,0,10,6,8,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184589 : Forces 13 101 12 [1,3,11,10,6,8,0,0,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272446 : Forces 13 101 13 [1,3,0,10,6,8,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272447 : Forces 13 101 13 [1,3,12,10,6,8,11,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step359850 : Forces 13 101 14 [1,3,0,10,6,8,11,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359851 : Forces 13 101 14 [1,3,13,10,6,8,11,12,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step359852 : Forces 13 101 14 [1,3,0,10,6,8,11,12,9,13,2,5] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step272448 : Forces 13 101 13 [1,3,0,10,6,8,11,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272449 : Forces 13 101 13 [1,3,0,10,6,8,11,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184590 : Forces 13 101 12 [1,3,0,10,6,8,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272448⟩, True.intro⟩, step272449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272450 : Forces 13 101 13 [1,3,0,10,6,8,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272451 : Forces 13 101 13 [1,3,12,10,6,8,0,11,9,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step272452 : Forces 13 101 13 [1,3,0,10,6,8,12,11,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272453 : Forces 13 101 13 [1,3,0,10,6,8,0,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184591 : Forces 13 101 12 [1,3,0,10,6,8,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272452⟩, True.intro⟩, True.intro⟩, step272453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272454 : Forces 13 101 13 [1,3,0,10,6,8,0,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step272455 : Forces 13 101 13 [1,3,12,10,6,8,0,0,9,11,2,5] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step272456 : Forces 13 101 13 [1,3,0,10,6,8,12,0,9,11,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step434558 : Forces 13 101 16 [1,3,0,10,6,8,0,12,9,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step434559 : Forces 13 101 16 [1,3,15,10,6,8,0,12,9,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434560 : Forces 13 101 16 [1,3,0,10,6,8,15,12,9,11,2,5] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step409456 : Forces 13 101 15 [1,3,0,10,6,8,0,12,9,11,2,5] [] Required := by
  refine splitGap ?_ step434558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359853 : Forces 13 101 14 [1,3,0,10,6,8,0,12,9,11,2,5] [] Required := by
  refine advance 4 6 ?_ step409456
  decide +kernel

theorem step272457 : Forces 13 101 13 [1,3,0,10,6,8,0,12,9,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359853
  decide +kernel

theorem step184592 : Forces 13 101 12 [1,3,0,10,6,8,0,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step272454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272456⟩, step272457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116034 : Forces 13 101 11 [1,3,0,10,6,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184590⟩, step184591⟩, True.intro⟩, step184592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184593 : Forces 13 101 12 [1,3,0,0,6,8,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step184594 : Forces 13 101 12 [1,3,11,0,6,8,10,0,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272458 : Forces 13 101 13 [1,3,0,11,6,8,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272459 : Forces 13 101 13 [1,3,12,11,6,8,10,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step359854 : Forces 13 101 14 [1,3,0,11,6,8,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359855 : Forces 13 101 14 [1,3,13,11,6,8,10,12,9,0,2,5] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step359856 : Forces 13 101 14 [1,3,0,11,6,8,10,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step272460 : Forces 13 101 13 [1,3,0,11,6,8,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272461 : Forces 13 101 13 [1,3,0,11,6,8,10,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184595 : Forces 13 101 12 [1,3,0,11,6,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272460⟩, True.intro⟩, step272461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272462 : Forces 13 101 13 [1,3,0,0,6,8,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359857 : Forces 13 101 14 [1,3,12,0,6,8,10,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359858 : Forces 13 101 14 [1,3,12,13,6,8,10,11,9,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step359859 : Forces 13 101 14 [1,3,12,0,6,8,10,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272463 : Forces 13 101 13 [1,3,12,0,6,8,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step359857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272464 : Forces 13 101 13 [1,3,0,12,6,8,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step272465 : Forces 13 101 13 [1,3,0,0,6,8,10,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step184596 : Forces 13 101 12 [1,3,0,0,6,8,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272463⟩, step272464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184597 : Forces 13 101 12 [1,3,0,0,6,8,10,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116035 : Forces 13 101 11 [1,3,0,0,6,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184594⟩, step184595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184596⟩, True.intro⟩, step184597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184598 : Forces 13 101 12 [1,3,0,0,6,8,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184599 : Forces 13 101 12 [1,3,11,0,6,8,0,10,9,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step272466 : Forces 13 101 13 [1,3,0,11,6,8,0,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272467 : Forces 13 101 13 [1,3,12,11,6,8,0,10,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step359860 : Forces 13 101 14 [1,3,0,11,6,8,12,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359861 : Forces 13 101 14 [1,3,13,11,6,8,12,10,9,0,2,5] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step359862 : Forces 13 101 14 [1,3,0,11,6,8,12,10,9,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272468 : Forces 13 101 13 [1,3,0,11,6,8,12,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step359860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272469 : Forces 13 101 13 [1,3,0,11,6,8,0,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184600 : Forces 13 101 12 [1,3,0,11,6,8,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272468⟩, True.intro⟩, True.intro⟩, step272469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184601 : Forces 13 101 12 [1,3,0,0,6,8,11,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step272470 : Forces 13 101 13 [1,3,0,0,6,8,0,10,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step272471 : Forces 13 101 13 [1,3,12,0,6,8,0,10,9,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step272472 : Forces 13 101 13 [1,3,0,12,6,8,0,10,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step272473 : Forces 13 101 13 [1,3,0,0,6,8,12,10,9,11,2,5] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step184602 : Forces 13 101 12 [1,3,0,0,6,8,0,10,9,11,2,5] [] Required := by
  refine splitGap ?_ step272470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272471⟩, step272472⟩, True.intro⟩, True.intro⟩, step272473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116036 : Forces 13 101 11 [1,3,0,0,6,8,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184599⟩, step184600⟩, True.intro⟩, True.intro⟩, step184601⟩, True.intro⟩, True.intro⟩, step184602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116037 : Forces 13 101 11 [1,3,0,0,6,8,0,0,9,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step62780 : Forces 13 101 10 [1,3,0,0,6,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116033⟩, step116034⟩, True.intro⟩, True.intro⟩, step116035⟩, step116036⟩, True.intro⟩, step116037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62781 : Forces 13 101 10 [1,3,0,0,6,8,0,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step29503 : Forces 13 101 9 [1,3,0,0,6,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62776⟩, step62777⟩, True.intro⟩, True.intro⟩, step62778⟩, step62779⟩, step62780⟩, step62781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62782 : Forces 13 101 10 [1,3,0,0,6,0,8,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step116038 : Forces 13 101 11 [1,3,9,0,6,0,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step116039 : Forces 13 101 11 [1,3,9,10,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step116040 : Forces 13 101 11 [1,3,9,0,6,10,8,0,0,0,2,5] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step184603 : Forces 13 101 12 [1,3,9,0,6,0,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step184604 : Forces 13 101 12 [1,3,9,11,6,0,8,10,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step184605 : Forces 13 101 12 [1,3,9,0,6,11,8,10,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step409457 : Forces 13 101 15 [1,3,9,0,6,0,8,10,11,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409458 : Forces 13 101 15 [1,3,9,14,6,0,8,10,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step434561 : Forces 13 101 16 [1,3,9,0,6,14,8,10,11,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434562 : Forces 13 101 16 [1,3,9,15,6,14,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step434563 : Forces 13 101 16 [1,3,9,0,6,14,8,10,11,15,2,5] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step409459 : Forces 13 101 15 [1,3,9,0,6,14,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step434561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409460 : Forces 13 101 15 [1,3,9,0,6,0,8,10,11,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step359863 : Forces 13 101 14 [1,3,9,0,6,0,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step409457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409458⟩, True.intro⟩, step409459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272474 : Forces 13 101 13 [1,3,9,0,6,0,8,10,11,0,2,5] [] Required := by
  refine advance 0 3 ?_ step359863
  decide +kernel

theorem step184606 : Forces 13 101 12 [1,3,9,0,6,0,8,10,11,0,2,5] [] Required := by
  refine advance 1 3 ?_ step272474
  decide +kernel

theorem step184607 : Forces 13 101 12 [1,3,9,0,6,0,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116041 : Forces 13 101 11 [1,3,9,0,6,0,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184604⟩, True.intro⟩, step184605⟩, True.intro⟩, True.intro⟩, step184606⟩, step184607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184608 : Forces 13 101 12 [1,3,9,0,6,0,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step184609 : Forces 13 101 12 [1,3,9,11,6,0,8,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step184610 : Forces 13 101 12 [1,3,9,0,6,11,8,0,10,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409461 : Forces 13 101 15 [1,3,9,0,6,0,8,11,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409462 : Forces 13 101 15 [1,3,9,14,6,0,8,11,10,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step434564 : Forces 13 101 16 [1,3,9,0,6,14,8,11,10,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434565 : Forces 13 101 16 [1,3,9,15,6,14,8,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step434566 : Forces 13 101 16 [1,3,9,0,6,14,8,11,10,15,2,5] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step409463 : Forces 13 101 15 [1,3,9,0,6,14,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step434564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409464 : Forces 13 101 15 [1,3,9,0,6,0,8,11,10,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step359864 : Forces 13 101 14 [1,3,9,0,6,0,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step409461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409462⟩, True.intro⟩, step409463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272475 : Forces 13 101 13 [1,3,9,0,6,0,8,11,10,0,2,5] [] Required := by
  refine advance 0 3 ?_ step359864
  decide +kernel

theorem step184611 : Forces 13 101 12 [1,3,9,0,6,0,8,11,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step272475
  decide +kernel

theorem step184612 : Forces 13 101 12 [1,3,9,0,6,0,8,0,10,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116042 : Forces 13 101 11 [1,3,9,0,6,0,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184609⟩, True.intro⟩, step184610⟩, True.intro⟩, step184611⟩, True.intro⟩, step184612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116043 : Forces 13 101 11 [1,3,9,0,6,0,8,0,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62783 : Forces 13 101 10 [1,3,9,0,6,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116039⟩, True.intro⟩, step116040⟩, True.intro⟩, step116041⟩, step116042⟩, step116043⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
