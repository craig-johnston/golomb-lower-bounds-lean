import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24580 : Forces 13 101 9 [1,2,0,0,0,6,0,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24581 : Forces 13 101 9 [1,2,8,0,0,6,0,0,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step106527 : Forces 13 101 11 [1,2,0,8,0,6,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106528 : Forces 13 101 11 [1,2,10,8,0,6,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step106529 : Forces 13 101 11 [1,2,0,8,10,6,0,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step106530 : Forces 13 101 11 [1,2,0,8,0,6,10,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step172409 : Forces 13 101 12 [1,2,0,8,0,6,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172410 : Forces 13 101 12 [1,2,11,8,0,6,0,10,0,7,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step352086 : Forces 13 101 14 [1,2,0,8,11,6,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352087 : Forces 13 101 14 [1,2,13,8,11,6,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352088 : Forces 13 101 14 [1,2,0,8,11,6,13,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step352089 : Forces 13 101 14 [1,2,0,8,11,6,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step260372 : Forces 13 101 13 [1,2,0,8,11,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step352086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352088⟩, True.intro⟩, step352089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172411 : Forces 13 101 12 [1,2,0,8,11,6,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260372
  decide +kernel

theorem step352090 : Forces 13 101 14 [1,2,0,8,0,6,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352091 : Forces 13 101 14 [1,2,13,8,0,6,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352092 : Forces 13 101 14 [1,2,0,8,13,6,11,10,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step405366 : Forces 13 101 15 [1,2,0,8,0,6,11,10,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405367 : Forces 13 101 15 [1,2,14,8,0,6,11,10,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405368 : Forces 13 101 15 [1,2,0,8,14,6,11,10,13,7,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step352093 : Forces 13 101 14 [1,2,0,8,0,6,11,10,13,7,5,4] [] Required := by
  refine splitGap ?_ step405366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405367⟩, True.intro⟩, step405368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260373 : Forces 13 101 13 [1,2,0,8,0,6,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step352090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352091⟩, True.intro⟩, step352092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172412 : Forces 13 101 12 [1,2,0,8,0,6,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260373
  decide +kernel

theorem step172413 : Forces 13 101 12 [1,2,0,8,0,6,0,10,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106531 : Forces 13 101 11 [1,2,0,8,0,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step172409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172410⟩, True.intro⟩, step172411⟩, True.intro⟩, step172412⟩, True.intro⟩, step172413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106532 : Forces 13 101 11 [1,2,0,8,0,6,0,0,10,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step55005 : Forces 13 101 10 [1,2,0,8,0,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106528⟩, True.intro⟩, step106529⟩, True.intro⟩, step106530⟩, step106531⟩, step106532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24582 : Forces 13 101 9 [1,2,0,8,0,6,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55005
  decide +kernel

theorem step106533 : Forces 13 101 11 [1,2,0,0,8,6,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step106534 : Forces 13 101 11 [1,2,10,0,8,6,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172414 : Forces 13 101 12 [1,2,0,10,8,6,0,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step172415 : Forces 13 101 12 [1,2,11,10,8,6,0,0,0,7,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step172416 : Forces 13 101 12 [1,2,0,10,8,6,11,0,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step352094 : Forces 13 101 14 [1,2,0,10,8,6,0,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352095 : Forces 13 101 14 [1,2,13,10,8,6,0,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352096 : Forces 13 101 14 [1,2,0,10,8,6,13,11,0,7,5,4] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step352097 : Forces 13 101 14 [1,2,0,10,8,6,0,11,13,7,5,4] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step260374 : Forces 13 101 13 [1,2,0,10,8,6,0,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step352094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352096⟩, True.intro⟩, step352097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172417 : Forces 13 101 12 [1,2,0,10,8,6,0,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260374
  decide +kernel

theorem step172418 : Forces 13 101 12 [1,2,0,10,8,6,0,0,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106535 : Forces 13 101 11 [1,2,0,10,8,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step172414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172416⟩, step172417⟩, step172418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106536 : Forces 13 101 11 [1,2,0,0,8,6,10,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step172419 : Forces 13 101 12 [1,2,0,0,8,6,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step172420 : Forces 13 101 12 [1,2,11,0,8,6,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step352098 : Forces 13 101 14 [1,2,0,11,8,6,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352099 : Forces 13 101 14 [1,2,13,11,8,6,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352100 : Forces 13 101 14 [1,2,0,11,8,6,13,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step352101 : Forces 13 101 14 [1,2,0,11,8,6,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step260375 : Forces 13 101 13 [1,2,0,11,8,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step352098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352100⟩, True.intro⟩, step352101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172421 : Forces 13 101 12 [1,2,0,11,8,6,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260375
  decide +kernel

theorem step352102 : Forces 13 101 14 [1,2,0,0,8,6,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352103 : Forces 13 101 14 [1,2,13,0,8,6,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352104 : Forces 13 101 14 [1,2,0,13,8,6,11,10,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step352105 : Forces 13 101 14 [1,2,0,0,8,6,11,10,13,7,5,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step260376 : Forces 13 101 13 [1,2,0,0,8,6,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step352102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352103⟩, step352104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172422 : Forces 13 101 12 [1,2,0,0,8,6,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260376
  decide +kernel

theorem step172423 : Forces 13 101 12 [1,2,0,0,8,6,0,10,11,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step106537 : Forces 13 101 11 [1,2,0,0,8,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step172419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172420⟩, step172421⟩, True.intro⟩, True.intro⟩, step172422⟩, True.intro⟩, step172423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106538 : Forces 13 101 11 [1,2,0,0,8,6,0,0,10,7,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step55006 : Forces 13 101 10 [1,2,0,0,8,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106534⟩, step106535⟩, True.intro⟩, True.intro⟩, step106536⟩, step106537⟩, step106538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24583 : Forces 13 101 9 [1,2,0,0,8,6,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55006
  decide +kernel

theorem step106539 : Forces 13 101 11 [1,2,0,0,0,6,8,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step106540 : Forces 13 101 11 [1,2,10,0,0,6,8,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172424 : Forces 13 101 12 [1,2,0,10,0,6,8,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172425 : Forces 13 101 12 [1,2,11,10,0,6,8,0,0,7,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step352106 : Forces 13 101 14 [1,2,0,10,11,6,8,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352107 : Forces 13 101 14 [1,2,13,10,11,6,8,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352108 : Forces 13 101 14 [1,2,0,10,11,6,8,13,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step352109 : Forces 13 101 14 [1,2,0,10,11,6,8,0,13,7,5,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step260377 : Forces 13 101 13 [1,2,0,10,11,6,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step352106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352108⟩, step352109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172426 : Forces 13 101 12 [1,2,0,10,11,6,8,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260377
  decide +kernel

theorem step352110 : Forces 13 101 14 [1,2,0,10,0,6,8,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352111 : Forces 13 101 14 [1,2,13,10,0,6,8,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352112 : Forces 13 101 14 [1,2,0,10,13,6,8,11,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step352113 : Forces 13 101 14 [1,2,0,10,0,6,8,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step260378 : Forces 13 101 13 [1,2,0,10,0,6,8,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step352110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352111⟩, True.intro⟩, step352112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172427 : Forces 13 101 12 [1,2,0,10,0,6,8,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260378
  decide +kernel

theorem step352114 : Forces 13 101 14 [1,2,0,10,0,6,8,0,11,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step352115 : Forces 13 101 14 [1,2,13,10,0,6,8,0,11,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352116 : Forces 13 101 14 [1,2,0,10,13,6,8,0,11,7,5,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step352117 : Forces 13 101 14 [1,2,0,10,0,6,8,13,11,7,5,4] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step260379 : Forces 13 101 13 [1,2,0,10,0,6,8,0,11,7,5,4] [] Required := by
  refine splitGap ?_ step352114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352115⟩, True.intro⟩, step352116⟩, True.intro⟩, True.intro⟩, step352117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172428 : Forces 13 101 12 [1,2,0,10,0,6,8,0,11,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260379
  decide +kernel

theorem step106541 : Forces 13 101 11 [1,2,0,10,0,6,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step172424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172425⟩, True.intro⟩, step172426⟩, True.intro⟩, True.intro⟩, step172427⟩, step172428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106542 : Forces 13 101 11 [1,2,0,0,10,6,8,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step172429 : Forces 13 101 12 [1,2,0,0,0,6,8,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step172430 : Forces 13 101 12 [1,2,11,0,0,6,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step352118 : Forces 13 101 14 [1,2,0,11,0,6,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352119 : Forces 13 101 14 [1,2,13,11,0,6,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352120 : Forces 13 101 14 [1,2,0,11,13,6,8,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step432726 : Forces 13 101 16 [1,2,0,11,0,6,8,10,13,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432727 : Forces 13 101 16 [1,2,15,11,0,6,8,10,13,7,5,4] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step432728 : Forces 13 101 16 [1,2,0,11,15,6,8,10,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step405369 : Forces 13 101 15 [1,2,0,11,0,6,8,10,13,7,5,4] [] Required := by
  refine splitGap ?_ step432726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432727⟩, True.intro⟩, step432728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352121 : Forces 13 101 14 [1,2,0,11,0,6,8,10,13,7,5,4] [] Required := by
  refine advance 5 7 ?_ step405369
  decide +kernel

theorem step260380 : Forces 13 101 13 [1,2,0,11,0,6,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step352118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352119⟩, True.intro⟩, step352120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172431 : Forces 13 101 12 [1,2,0,11,0,6,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260380
  decide +kernel

theorem step172432 : Forces 13 101 12 [1,2,0,0,11,6,8,10,0,7,5,4] [] Required := by
  refine priced 10000 [(2222,p 0xb92940b1c318818c2),(1111,p 0x1294891c318818c2),(4445,p 0x2108)] ?_
  decide +kernel

theorem step172433 : Forces 13 101 12 [1,2,0,0,0,6,8,10,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106543 : Forces 13 101 11 [1,2,0,0,0,6,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step172429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172430⟩, step172431⟩, step172432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106544 : Forces 13 101 11 [1,2,0,0,0,6,8,0,10,7,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x54941c420c3cd24418820c2),(1428,p 0x842069218c6)] ?_
  decide +kernel

theorem step55007 : Forces 13 101 10 [1,2,0,0,0,6,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106540⟩, step106541⟩, step106542⟩, True.intro⟩, True.intro⟩, step106543⟩, step106544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24584 : Forces 13 101 9 [1,2,0,0,0,6,8,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55007
  decide +kernel

theorem step106545 : Forces 13 101 11 [1,2,0,0,0,6,0,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106546 : Forces 13 101 11 [1,2,10,0,0,6,0,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172434 : Forces 13 101 12 [1,2,0,10,0,6,0,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172435 : Forces 13 101 12 [1,2,11,10,0,6,0,8,0,7,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step352122 : Forces 13 101 14 [1,2,0,10,11,6,0,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352123 : Forces 13 101 14 [1,2,13,10,11,6,0,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352124 : Forces 13 101 14 [1,2,0,10,11,6,13,8,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step352125 : Forces 13 101 14 [1,2,0,10,11,6,0,8,13,7,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step260381 : Forces 13 101 13 [1,2,0,10,11,6,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step352122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352124⟩, True.intro⟩, step352125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172436 : Forces 13 101 12 [1,2,0,10,11,6,0,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260381
  decide +kernel

theorem step352126 : Forces 13 101 14 [1,2,0,10,0,6,11,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352127 : Forces 13 101 14 [1,2,13,10,0,6,11,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352128 : Forces 13 101 14 [1,2,0,10,13,6,11,8,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step352129 : Forces 13 101 14 [1,2,0,10,0,6,11,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step260382 : Forces 13 101 13 [1,2,0,10,0,6,11,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step352126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352127⟩, True.intro⟩, step352128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172437 : Forces 13 101 12 [1,2,0,10,0,6,11,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260382
  decide +kernel

theorem step172438 : Forces 13 101 12 [1,2,0,10,0,6,0,8,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106547 : Forces 13 101 11 [1,2,0,10,0,6,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step172434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172435⟩, True.intro⟩, step172436⟩, True.intro⟩, step172437⟩, True.intro⟩, step172438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106548 : Forces 13 101 11 [1,2,0,0,10,6,0,8,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step106549 : Forces 13 101 11 [1,2,0,0,0,6,10,8,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step106550 : Forces 13 101 11 [1,2,0,0,0,6,0,8,10,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step55008 : Forces 13 101 10 [1,2,0,0,0,6,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step106545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106546⟩, step106547⟩, step106548⟩, True.intro⟩, step106549⟩, True.intro⟩, step106550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24585 : Forces 13 101 9 [1,2,0,0,0,6,0,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55008
  decide +kernel

theorem step24586 : Forces 13 101 9 [1,2,0,0,0,6,0,0,8,7,5,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step11060 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step24580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24581⟩, step24582⟩, step24583⟩, True.intro⟩, step24584⟩, step24585⟩, step24586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11061 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11062 : Forces 13 101 8 [1,2,7,0,0,0,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
