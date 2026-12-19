import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32232 : Forces 13 101 9 [1,3,0,6,0,5,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32233 : Forces 13 101 9 [1,3,8,6,0,5,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8caaa92730f18a40c51852882942),(294,p 0xc98b5154d11ce61a2948),(1177,p 0xc98b5134d11ce61a2948),(294,p 0x62d64d3447398294a)] ?_
  decide +kernel

theorem step68647 : Forces 13 101 10 [1,3,0,6,8,5,0,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step68648 : Forces 13 101 10 [1,3,9,6,8,5,0,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68649 : Forces 13 101 10 [1,3,0,6,8,5,9,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step68650 : Forces 13 101 10 [1,3,0,6,8,5,0,9,0,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step125399 : Forces 13 101 11 [1,3,0,6,8,5,0,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step125400 : Forces 13 101 11 [1,3,10,6,8,5,0,0,9,7,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step199517 : Forces 13 101 12 [1,3,0,6,8,5,10,0,9,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199518 : Forces 13 101 12 [1,3,11,6,8,5,10,0,9,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step199519 : Forces 13 101 12 [1,3,0,6,8,5,10,11,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step199520 : Forces 13 101 12 [1,3,0,6,8,5,10,0,9,7,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step125401 : Forces 13 101 11 [1,3,0,6,8,5,10,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step199517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199519⟩, True.intro⟩, True.intro⟩, step199520⟩, True.intro⟩
  decide +kernel

theorem step125402 : Forces 13 101 11 [1,3,0,6,8,5,0,10,9,7,0,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step125403 : Forces 13 101 11 [1,3,0,6,8,5,0,0,9,7,10,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step68651 : Forces 13 101 10 [1,3,0,6,8,5,0,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step125399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125401⟩, step125402⟩, True.intro⟩, True.intro⟩, step125403⟩, True.intro⟩
  decide +kernel

theorem step125404 : Forces 13 101 11 [1,3,0,6,8,5,0,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step125405 : Forces 13 101 11 [1,3,10,6,8,5,0,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step289370 : Forces 13 101 13 [1,3,0,6,8,5,10,0,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step289371 : Forces 13 101 13 [1,3,12,6,8,5,10,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step449634 : Forces 13 101 18 [1,3,0,6,8,5,10,12,0,7,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449635 : Forces 13 101 18 [1,3,17,6,8,5,10,12,0,7,9,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step449636 : Forces 13 101 18 [1,3,0,6,8,5,10,12,17,7,9,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step445934 : Forces 13 101 17 [1,3,0,6,8,5,10,12,0,7,9,2] [] Required := by
  refine splitGap ?_ step449634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436402 : Forces 13 101 16 [1,3,0,6,8,5,10,12,0,7,9,2] [] Required := by
  refine advance 9 11 ?_ step445934
  decide +kernel

theorem step414098 : Forces 13 101 15 [1,3,0,6,8,5,10,12,0,7,9,2] [] Required := by
  refine advance 5 7 ?_ step436402
  decide +kernel

theorem step368945 : Forces 13 101 14 [1,3,0,6,8,5,10,12,0,7,9,2] [] Required := by
  refine advance 3 5 ?_ step414098
  decide +kernel

theorem step289372 : Forces 13 101 13 [1,3,0,6,8,5,10,12,0,7,9,2] [] Required := by
  refine advance 4 6 ?_ step368945
  decide +kernel

theorem step289373 : Forces 13 101 13 [1,3,0,6,8,5,10,0,12,7,9,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step199521 : Forces 13 101 12 [1,3,0,6,8,5,10,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step289370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289372⟩, step289373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125406 : Forces 13 101 11 [1,3,0,6,8,5,10,0,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step199521
  decide +kernel

theorem step289374 : Forces 13 101 13 [1,3,0,6,8,5,0,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289375 : Forces 13 101 13 [1,3,12,6,8,5,0,10,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step436403 : Forces 13 101 16 [1,3,0,6,8,5,12,10,0,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436404 : Forces 13 101 16 [1,3,15,6,8,5,12,10,0,7,9,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436405 : Forces 13 101 16 [1,3,0,6,8,5,12,10,15,7,9,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step414099 : Forces 13 101 15 [1,3,0,6,8,5,12,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step436403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368946 : Forces 13 101 14 [1,3,0,6,8,5,12,10,0,7,9,2] [] Required := by
  refine advance 3 5 ?_ step414099
  decide +kernel

theorem step289376 : Forces 13 101 13 [1,3,0,6,8,5,12,10,0,7,9,2] [] Required := by
  refine advance 4 6 ?_ step368946
  decide +kernel

theorem step289377 : Forces 13 101 13 [1,3,0,6,8,5,0,10,12,7,9,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step199522 : Forces 13 101 12 [1,3,0,6,8,5,0,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step289374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289376⟩, True.intro⟩, step289377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125407 : Forces 13 101 11 [1,3,0,6,8,5,0,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step199522
  decide +kernel

theorem step289378 : Forces 13 101 13 [1,3,0,6,8,5,0,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step289379 : Forces 13 101 13 [1,3,12,6,8,5,0,0,10,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step289380 : Forces 13 101 13 [1,3,0,6,8,5,12,0,10,7,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step436406 : Forces 13 101 16 [1,3,0,6,8,5,0,12,10,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436407 : Forces 13 101 16 [1,3,15,6,8,5,0,12,10,7,9,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436408 : Forces 13 101 16 [1,3,0,6,8,5,15,12,10,7,9,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step414100 : Forces 13 101 15 [1,3,0,6,8,5,0,12,10,7,9,2] [] Required := by
  refine splitGap ?_ step436406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368947 : Forces 13 101 14 [1,3,0,6,8,5,0,12,10,7,9,2] [] Required := by
  refine advance 3 5 ?_ step414100
  decide +kernel

theorem step289381 : Forces 13 101 13 [1,3,0,6,8,5,0,12,10,7,9,2] [] Required := by
  refine advance 4 6 ?_ step368947
  decide +kernel

theorem step199523 : Forces 13 101 12 [1,3,0,6,8,5,0,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step289378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289380⟩, step289381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125408 : Forces 13 101 11 [1,3,0,6,8,5,0,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step199523
  decide +kernel

theorem step68652 : Forces 13 101 10 [1,3,0,6,8,5,0,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step125404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125406⟩, step125407⟩, step125408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32234 : Forces 13 101 9 [1,3,0,6,8,5,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68649⟩, step68650⟩, step68651⟩, True.intro⟩, step68652⟩, True.intro⟩
  decide +kernel

theorem step68653 : Forces 13 101 10 [1,3,0,6,0,5,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step68654 : Forces 13 101 10 [1,3,9,6,0,5,8,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step125409 : Forces 13 101 11 [1,3,0,6,9,5,8,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step125410 : Forces 13 101 11 [1,3,10,6,9,5,8,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125411 : Forces 13 101 11 [1,3,0,6,9,5,8,10,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step199524 : Forces 13 101 12 [1,3,0,6,9,5,8,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199525 : Forces 13 101 12 [1,3,11,6,9,5,8,0,10,7,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step199526 : Forces 13 101 12 [1,3,0,6,9,5,8,11,10,7,0,2] [] Required := by
  refine collision 3 7 7 10 28 ?_
  decide +kernel

theorem step199527 : Forces 13 101 12 [1,3,0,6,9,5,8,0,10,7,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step125412 : Forces 13 101 11 [1,3,0,6,9,5,8,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step199524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199526⟩, True.intro⟩, True.intro⟩, step199527⟩, True.intro⟩
  decide +kernel

theorem step199528 : Forces 13 101 12 [1,3,0,6,9,5,8,0,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step199529 : Forces 13 101 12 [1,3,11,6,9,5,8,0,0,7,10,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199530 : Forces 13 101 12 [1,3,0,6,9,5,8,11,0,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199531 : Forces 13 101 12 [1,3,0,6,9,5,8,0,11,7,10,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step125413 : Forces 13 101 11 [1,3,0,6,9,5,8,0,0,7,10,2] [] Required := by
  refine splitGap ?_ step199528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199530⟩, step199531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68655 : Forces 13 101 10 [1,3,0,6,9,5,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step125409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125411⟩, step125412⟩, True.intro⟩, step125413⟩, True.intro⟩
  decide +kernel

theorem step125414 : Forces 13 101 11 [1,3,0,6,0,5,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125415 : Forces 13 101 11 [1,3,10,6,0,5,8,9,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125416 : Forces 13 101 11 [1,3,0,6,10,5,8,9,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step125417 : Forces 13 101 11 [1,3,0,6,0,5,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step125418 : Forces 13 101 11 [1,3,0,6,0,5,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step68656 : Forces 13 101 10 [1,3,0,6,0,5,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step125414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125415⟩, True.intro⟩, step125416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125417⟩, True.intro⟩, step125418⟩, True.intro⟩
  decide +kernel

theorem step68657 : Forces 13 101 10 [1,3,0,6,0,5,8,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125419 : Forces 13 101 11 [1,3,0,6,0,5,8,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step125420 : Forces 13 101 11 [1,3,10,6,0,5,8,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step125421 : Forces 13 101 11 [1,3,0,6,10,5,8,0,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step125422 : Forces 13 101 11 [1,3,0,6,0,5,8,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step289382 : Forces 13 101 13 [1,3,0,6,0,5,8,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289383 : Forces 13 101 13 [1,3,12,6,0,5,8,0,10,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step289384 : Forces 13 101 13 [1,3,0,6,12,5,8,0,10,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step289385 : Forces 13 101 13 [1,3,0,6,0,5,8,12,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step199532 : Forces 13 101 12 [1,3,0,6,0,5,8,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step289382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289383⟩, True.intro⟩, step289384⟩, True.intro⟩, True.intro⟩, step289385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125423 : Forces 13 101 11 [1,3,0,6,0,5,8,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step199532
  decide +kernel

theorem step68658 : Forces 13 101 10 [1,3,0,6,0,5,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step125419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125420⟩, True.intro⟩, step125421⟩, True.intro⟩, True.intro⟩, step125422⟩, step125423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32235 : Forces 13 101 9 [1,3,0,6,0,5,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68654⟩, True.intro⟩, step68655⟩, True.intro⟩, True.intro⟩, step68656⟩, step68657⟩, True.intro⟩, step68658⟩, True.intro⟩
  decide +kernel

theorem step68659 : Forces 13 101 10 [1,3,0,6,0,5,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68660 : Forces 13 101 10 [1,3,9,6,0,5,0,8,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step68661 : Forces 13 101 10 [1,3,0,6,9,5,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step125424 : Forces 13 101 11 [1,3,0,6,0,5,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125425 : Forces 13 101 11 [1,3,10,6,0,5,9,8,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step125426 : Forces 13 101 11 [1,3,0,6,10,5,9,8,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step125427 : Forces 13 101 11 [1,3,0,6,0,5,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step125428 : Forces 13 101 11 [1,3,0,6,0,5,9,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step68662 : Forces 13 101 10 [1,3,0,6,0,5,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step125424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125425⟩, True.intro⟩, step125426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125427⟩, True.intro⟩, step125428⟩, True.intro⟩
  decide +kernel

theorem step125429 : Forces 13 101 11 [1,3,0,6,0,5,0,8,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125430 : Forces 13 101 11 [1,3,10,6,0,5,0,8,9,7,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step125431 : Forces 13 101 11 [1,3,0,6,10,5,0,8,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125432 : Forces 13 101 11 [1,3,0,6,0,5,10,8,9,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step125433 : Forces 13 101 11 [1,3,0,6,0,5,0,8,9,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68663 : Forces 13 101 10 [1,3,0,6,0,5,0,8,9,7,0,2] [] Required := by
  refine splitGap ?_ step125429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125430⟩, True.intro⟩, step125431⟩, True.intro⟩, step125432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125433⟩, True.intro⟩
  decide +kernel

theorem step125434 : Forces 13 101 11 [1,3,0,6,0,5,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125435 : Forces 13 101 11 [1,3,10,6,0,5,0,8,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step125436 : Forces 13 101 11 [1,3,0,6,10,5,0,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step125437 : Forces 13 101 11 [1,3,0,6,0,5,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step125438 : Forces 13 101 11 [1,3,0,6,0,5,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step68664 : Forces 13 101 10 [1,3,0,6,0,5,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step125434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125435⟩, True.intro⟩, step125436⟩, True.intro⟩, step125437⟩, True.intro⟩, step125438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32236 : Forces 13 101 9 [1,3,0,6,0,5,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step68659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68660⟩, True.intro⟩, step68661⟩, True.intro⟩, step68662⟩, True.intro⟩, step68663⟩, True.intro⟩, step68664⟩, True.intro⟩
  decide +kernel

theorem step68665 : Forces 13 101 10 [1,3,0,6,0,5,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68666 : Forces 13 101 10 [1,3,9,6,0,5,0,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step68667 : Forces 13 101 10 [1,3,0,6,9,5,0,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step68668 : Forces 13 101 10 [1,3,0,6,0,5,9,0,8,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125439 : Forces 13 101 11 [1,3,0,6,0,5,0,9,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125440 : Forces 13 101 11 [1,3,10,6,0,5,0,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a099273111ca40a51852882942),(1,p 0x19316a18b49320e61e3148),(1,p 0xc98b5111ce61a2948)] ?_
  decide +kernel

theorem step125441 : Forces 13 101 11 [1,3,0,6,10,5,0,9,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125442 : Forces 13 101 11 [1,3,0,6,0,5,10,9,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step125443 : Forces 13 101 11 [1,3,0,6,0,5,0,9,8,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68669 : Forces 13 101 10 [1,3,0,6,0,5,0,9,8,7,0,2] [] Required := by
  refine splitGap ?_ step125439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125440⟩, True.intro⟩, step125441⟩, True.intro⟩, step125442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125443⟩, True.intro⟩
  decide +kernel

theorem step125444 : Forces 13 101 11 [1,3,0,6,0,5,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125445 : Forces 13 101 11 [1,3,10,6,0,5,0,0,8,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step125446 : Forces 13 101 11 [1,3,0,6,10,5,0,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step125447 : Forces 13 101 11 [1,3,0,6,0,5,10,0,8,7,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step125448 : Forces 13 101 11 [1,3,0,6,0,5,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step68670 : Forces 13 101 10 [1,3,0,6,0,5,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step125444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125445⟩, True.intro⟩, step125446⟩, True.intro⟩, step125447⟩, step125448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32237 : Forces 13 101 9 [1,3,0,6,0,5,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step68665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68666⟩, True.intro⟩, step68667⟩, True.intro⟩, step68668⟩, step68669⟩, True.intro⟩, True.intro⟩, step68670⟩, True.intro⟩
  decide +kernel

theorem step68671 : Forces 13 101 10 [1,3,0,6,0,5,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68672 : Forces 13 101 10 [1,3,9,6,0,5,0,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step68673 : Forces 13 101 10 [1,3,0,6,9,5,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step199533 : Forces 13 101 12 [1,3,0,6,0,5,9,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step199534 : Forces 13 101 12 [1,3,11,6,0,5,9,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step199535 : Forces 13 101 12 [1,3,0,6,11,5,9,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step289386 : Forces 13 101 13 [1,3,0,6,0,5,9,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289387 : Forces 13 101 13 [1,3,12,6,0,5,9,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289388 : Forces 13 101 13 [1,3,0,6,12,5,9,11,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step368948 : Forces 13 101 14 [1,3,0,6,0,5,9,11,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step368949 : Forces 13 101 14 [1,3,13,6,0,5,9,11,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368950 : Forces 13 101 14 [1,3,0,6,13,5,9,11,12,7,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step289389 : Forces 13 101 13 [1,3,0,6,0,5,9,11,12,7,8,2] [] Required := by
  refine splitGap ?_ step368948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368949⟩, True.intro⟩, step368950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199536 : Forces 13 101 12 [1,3,0,6,0,5,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step289386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289387⟩, True.intro⟩, step289388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289390 : Forces 13 101 13 [1,3,0,6,0,5,9,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step289391 : Forces 13 101 13 [1,3,12,6,0,5,9,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289392 : Forces 13 101 13 [1,3,0,6,12,5,9,0,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289393 : Forces 13 101 13 [1,3,0,6,0,5,9,12,11,7,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step199537 : Forces 13 101 12 [1,3,0,6,0,5,9,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step289390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289391⟩, True.intro⟩, step289392⟩, True.intro⟩, True.intro⟩, step289393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125449 : Forces 13 101 11 [1,3,0,6,0,5,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step199533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199534⟩, True.intro⟩, step199535⟩, True.intro⟩, True.intro⟩, step199536⟩, step199537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68674 : Forces 13 101 10 [1,3,0,6,0,5,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125449
  decide +kernel

theorem step199538 : Forces 13 101 12 [1,3,0,6,0,5,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199539 : Forces 13 101 12 [1,3,11,6,0,5,0,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step199540 : Forces 13 101 12 [1,3,0,6,11,5,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step289394 : Forces 13 101 13 [1,3,0,6,0,5,11,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289395 : Forces 13 101 13 [1,3,12,6,0,5,11,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289396 : Forces 13 101 13 [1,3,0,6,12,5,11,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step368951 : Forces 13 101 14 [1,3,0,6,0,5,11,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step368952 : Forces 13 101 14 [1,3,13,6,0,5,11,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368953 : Forces 13 101 14 [1,3,0,6,13,5,11,9,12,7,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step289397 : Forces 13 101 13 [1,3,0,6,0,5,11,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step368951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368952⟩, True.intro⟩, step368953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199541 : Forces 13 101 12 [1,3,0,6,0,5,11,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step289394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289395⟩, True.intro⟩, step289396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289398 : Forces 13 101 13 [1,3,0,6,0,5,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289399 : Forces 13 101 13 [1,3,12,6,0,5,0,9,11,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289400 : Forces 13 101 13 [1,3,0,6,12,5,0,9,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289401 : Forces 13 101 13 [1,3,0,6,0,5,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step199542 : Forces 13 101 12 [1,3,0,6,0,5,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step289398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289399⟩, True.intro⟩, step289400⟩, True.intro⟩, step289401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125450 : Forces 13 101 11 [1,3,0,6,0,5,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step199538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199539⟩, True.intro⟩, step199540⟩, True.intro⟩, step199541⟩, True.intro⟩, step199542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68675 : Forces 13 101 10 [1,3,0,6,0,5,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125450
  decide +kernel

theorem step199543 : Forces 13 101 12 [1,3,0,6,0,5,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199544 : Forces 13 101 12 [1,3,11,6,0,5,0,0,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step199545 : Forces 13 101 12 [1,3,0,6,11,5,0,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step199546 : Forces 13 101 12 [1,3,0,6,0,5,11,0,9,7,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step289402 : Forces 13 101 13 [1,3,0,6,0,5,0,11,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289403 : Forces 13 101 13 [1,3,12,6,0,5,0,11,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289404 : Forces 13 101 13 [1,3,0,6,12,5,0,11,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289405 : Forces 13 101 13 [1,3,0,6,0,5,12,11,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step199547 : Forces 13 101 12 [1,3,0,6,0,5,0,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step289402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289403⟩, True.intro⟩, step289404⟩, True.intro⟩, step289405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125451 : Forces 13 101 11 [1,3,0,6,0,5,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step199543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199544⟩, True.intro⟩, step199545⟩, True.intro⟩, step199546⟩, step199547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68676 : Forces 13 101 10 [1,3,0,6,0,5,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125451
  decide +kernel

theorem step32238 : Forces 13 101 9 [1,3,0,6,0,5,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step68671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68672⟩, True.intro⟩, step68673⟩, True.intro⟩, step68674⟩, step68675⟩, step68676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14457 : Forces 13 101 8 [1,3,0,6,0,5,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32233⟩, True.intro⟩, step32234⟩, True.intro⟩, step32235⟩, step32236⟩, step32237⟩, True.intro⟩, step32238⟩, True.intro⟩
  decide +kernel

end Pure13L101
