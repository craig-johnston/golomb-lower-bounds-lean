import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95721 : Forces 13 101 10 [3,1,0,7,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step95722 : Forces 13 101 10 [3,1,9,7,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step160228 : Forces 13 101 11 [3,1,0,7,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step160229 : Forces 13 101 11 [3,1,10,7,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step244510 : Forces 13 101 12 [3,1,0,7,9,10,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244511 : Forces 13 101 12 [3,1,11,7,9,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step244512 : Forces 13 101 12 [3,1,0,7,9,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340560 : Forces 13 101 13 [3,1,0,7,9,10,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340561 : Forces 13 101 13 [3,1,12,7,9,10,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step399383 : Forces 13 101 14 [3,1,0,7,9,10,5,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399384 : Forces 13 101 14 [3,1,13,7,9,10,5,12,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399385 : Forces 13 101 14 [3,1,0,7,9,10,5,12,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340562 : Forces 13 101 13 [3,1,0,7,9,10,5,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step399383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340563 : Forces 13 101 13 [3,1,0,7,9,10,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step244513 : Forces 13 101 12 [3,1,0,7,9,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step340560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340562⟩, True.intro⟩, step340563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244514 : Forces 13 101 12 [3,1,0,7,9,10,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160230 : Forces 13 101 11 [3,1,0,7,9,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step244510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244512⟩, step244513⟩, step244514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244515 : Forces 13 101 12 [3,1,0,7,9,0,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244516 : Forces 13 101 12 [3,1,11,7,9,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step244517 : Forces 13 101 12 [3,1,0,7,9,11,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step340564 : Forces 13 101 13 [3,1,0,7,9,0,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340565 : Forces 13 101 13 [3,1,12,7,9,0,5,10,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step340566 : Forces 13 101 13 [3,1,0,7,9,12,5,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step399386 : Forces 13 101 14 [3,1,0,7,9,0,5,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399387 : Forces 13 101 14 [3,1,13,7,9,0,5,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399388 : Forces 13 101 14 [3,1,0,7,9,13,5,10,11,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step340567 : Forces 13 101 13 [3,1,0,7,9,0,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step399386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399387⟩, True.intro⟩, True.intro⟩, step399388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244518 : Forces 13 101 12 [3,1,0,7,9,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step340564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340565⟩, True.intro⟩, True.intro⟩, step340566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340568 : Forces 13 101 13 [3,1,0,7,9,0,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340569 : Forces 13 101 13 [3,1,12,7,9,0,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340570 : Forces 13 101 13 [3,1,0,7,9,12,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step399389 : Forces 13 101 14 [3,1,0,7,9,0,5,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399390 : Forces 13 101 14 [3,1,13,7,9,0,5,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399391 : Forces 13 101 14 [3,1,0,7,9,13,5,10,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step340571 : Forces 13 101 13 [3,1,0,7,9,0,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step399389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399390⟩, True.intro⟩, True.intro⟩, step399391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244519 : Forces 13 101 12 [3,1,0,7,9,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step340568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340569⟩, True.intro⟩, True.intro⟩, step340570⟩, True.intro⟩, True.intro⟩, step340571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160231 : Forces 13 101 11 [3,1,0,7,9,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step244515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244516⟩, True.intro⟩, True.intro⟩, step244517⟩, True.intro⟩, True.intro⟩, step244518⟩, step244519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244520 : Forces 13 101 12 [3,1,0,7,9,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244521 : Forces 13 101 12 [3,1,11,7,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step244522 : Forces 13 101 12 [3,1,0,7,9,11,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244523 : Forces 13 101 12 [3,1,0,7,9,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340572 : Forces 13 101 13 [3,1,0,7,9,0,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340573 : Forces 13 101 13 [3,1,12,7,9,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340574 : Forces 13 101 13 [3,1,0,7,9,12,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340575 : Forces 13 101 13 [3,1,0,7,9,0,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244524 : Forces 13 101 12 [3,1,0,7,9,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step340572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340573⟩, True.intro⟩, True.intro⟩, step340574⟩, True.intro⟩, step340575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160232 : Forces 13 101 11 [3,1,0,7,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step244520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244521⟩, True.intro⟩, True.intro⟩, step244522⟩, True.intro⟩, step244523⟩, True.intro⟩, step244524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160233 : Forces 13 101 11 [3,1,0,7,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step95723 : Forces 13 101 10 [3,1,0,7,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step160228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160229⟩, True.intro⟩, True.intro⟩, step160230⟩, True.intro⟩, step160231⟩, step160232⟩, step160233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160234 : Forces 13 101 11 [3,1,0,7,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step160235 : Forces 13 101 11 [3,1,10,7,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step244525 : Forces 13 101 12 [3,1,0,7,10,9,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244526 : Forces 13 101 12 [3,1,11,7,10,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step340576 : Forces 13 101 13 [3,1,0,7,10,9,5,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340577 : Forces 13 101 13 [3,1,12,7,10,9,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399392 : Forces 13 101 14 [3,1,0,7,10,9,5,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399393 : Forces 13 101 14 [3,1,13,7,10,9,5,11,12,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step399394 : Forces 13 101 14 [3,1,0,7,10,9,5,11,12,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340578 : Forces 13 101 13 [3,1,0,7,10,9,5,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step399392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399395 : Forces 13 101 14 [3,1,0,7,10,9,5,11,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399396 : Forces 13 101 14 [3,1,13,7,10,9,5,11,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399397 : Forces 13 101 14 [3,1,0,7,10,9,5,11,13,12,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step340579 : Forces 13 101 13 [3,1,0,7,10,9,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step399395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244527 : Forces 13 101 12 [3,1,0,7,10,9,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step340576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340578⟩, step340579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340580 : Forces 13 101 13 [3,1,0,7,10,9,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340581 : Forces 13 101 13 [3,1,12,7,10,9,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step340582 : Forces 13 101 13 [3,1,0,7,10,9,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340583 : Forces 13 101 13 [3,1,0,7,10,9,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step244528 : Forces 13 101 12 [3,1,0,7,10,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step340580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340582⟩, True.intro⟩, step340583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244529 : Forces 13 101 12 [3,1,0,7,10,9,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160236 : Forces 13 101 11 [3,1,0,7,10,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step244525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244527⟩, step244528⟩, step244529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244530 : Forces 13 101 12 [3,1,0,7,0,9,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244531 : Forces 13 101 12 [3,1,11,7,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340584 : Forces 13 101 13 [3,1,0,7,11,9,5,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340585 : Forces 13 101 13 [3,1,12,7,11,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step340586 : Forces 13 101 13 [3,1,0,7,11,9,5,10,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step340587 : Forces 13 101 13 [3,1,0,7,11,9,5,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step244532 : Forces 13 101 12 [3,1,0,7,11,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step340584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340586⟩, step340587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340588 : Forces 13 101 13 [3,1,0,7,0,9,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340589 : Forces 13 101 13 [3,1,12,7,0,9,5,10,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step340590 : Forces 13 101 13 [3,1,0,7,12,9,5,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step399398 : Forces 13 101 14 [3,1,0,7,0,9,5,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399399 : Forces 13 101 14 [3,1,13,7,0,9,5,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399400 : Forces 13 101 14 [3,1,0,7,13,9,5,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step340591 : Forces 13 101 13 [3,1,0,7,0,9,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step399398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399399⟩, True.intro⟩, step399400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244533 : Forces 13 101 12 [3,1,0,7,0,9,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step340588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340589⟩, True.intro⟩, step340590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340592 : Forces 13 101 13 [3,1,0,7,0,9,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step340593 : Forces 13 101 13 [3,1,12,7,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340594 : Forces 13 101 13 [3,1,0,7,12,9,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399401 : Forces 13 101 14 [3,1,0,7,0,9,5,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399402 : Forces 13 101 14 [3,1,13,7,0,9,5,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399403 : Forces 13 101 14 [3,1,0,7,13,9,5,10,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step340595 : Forces 13 101 13 [3,1,0,7,0,9,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step399401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399402⟩, True.intro⟩, step399403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244534 : Forces 13 101 12 [3,1,0,7,0,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step340592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340593⟩, True.intro⟩, step340594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160237 : Forces 13 101 11 [3,1,0,7,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step244530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244531⟩, True.intro⟩, step244532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244533⟩, step244534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244535 : Forces 13 101 12 [3,1,0,7,0,9,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244536 : Forces 13 101 12 [3,1,11,7,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step340596 : Forces 13 101 13 [3,1,0,7,11,9,5,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340597 : Forces 13 101 13 [3,1,12,7,11,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step340598 : Forces 13 101 13 [3,1,0,7,11,9,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step340599 : Forces 13 101 13 [3,1,0,7,11,9,5,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step244537 : Forces 13 101 12 [3,1,0,7,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step340596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340598⟩, True.intro⟩, step340599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340600 : Forces 13 101 13 [3,1,0,7,0,9,5,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340601 : Forces 13 101 13 [3,1,12,7,0,9,5,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340602 : Forces 13 101 13 [3,1,0,7,12,9,5,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step399404 : Forces 13 101 14 [3,1,0,7,0,9,5,11,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399405 : Forces 13 101 14 [3,1,13,7,0,9,5,11,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399406 : Forces 13 101 14 [3,1,0,7,13,9,5,11,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step340603 : Forces 13 101 13 [3,1,0,7,0,9,5,11,10,12,6,2] [] Required := by
  refine splitGap ?_ step399404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399405⟩, True.intro⟩, step399406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244538 : Forces 13 101 12 [3,1,0,7,0,9,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step340600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340601⟩, True.intro⟩, step340602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340604 : Forces 13 101 13 [3,1,0,7,0,9,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340605 : Forces 13 101 13 [3,1,12,7,0,9,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340606 : Forces 13 101 13 [3,1,0,7,12,9,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step340607 : Forces 13 101 13 [3,1,0,7,0,9,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244539 : Forces 13 101 12 [3,1,0,7,0,9,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step340604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340605⟩, True.intro⟩, step340606⟩, True.intro⟩, True.intro⟩, step340607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160238 : Forces 13 101 11 [3,1,0,7,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step244535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244536⟩, True.intro⟩, step244537⟩, True.intro⟩, True.intro⟩, step244538⟩, True.intro⟩, step244539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244540 : Forces 13 101 12 [3,1,0,7,0,9,5,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244541 : Forces 13 101 12 [3,1,11,7,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step244542 : Forces 13 101 12 [3,1,0,7,11,9,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244543 : Forces 13 101 12 [3,1,0,7,0,9,5,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step340608 : Forces 13 101 13 [3,1,0,7,0,9,5,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340609 : Forces 13 101 13 [3,1,12,7,0,9,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step340610 : Forces 13 101 13 [3,1,0,7,12,9,5,0,11,10,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step399407 : Forces 13 101 14 [3,1,0,7,0,9,5,12,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399408 : Forces 13 101 14 [3,1,13,7,0,9,5,12,11,10,6,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step399409 : Forces 13 101 14 [3,1,0,7,13,9,5,12,11,10,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step340611 : Forces 13 101 13 [3,1,0,7,0,9,5,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step399407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399408⟩, True.intro⟩, step399409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244544 : Forces 13 101 12 [3,1,0,7,0,9,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step340608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340609⟩, True.intro⟩, step340610⟩, True.intro⟩, True.intro⟩, step340611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160239 : Forces 13 101 11 [3,1,0,7,0,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step244540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244541⟩, True.intro⟩, step244542⟩, True.intro⟩, True.intro⟩, step244543⟩, step244544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95724 : Forces 13 101 10 [3,1,0,7,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step160234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160235⟩, True.intro⟩, step160236⟩, True.intro⟩, True.intro⟩, step160237⟩, step160238⟩, step160239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160240 : Forces 13 101 11 [3,1,0,7,0,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160241 : Forces 13 101 11 [3,1,10,7,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step244545 : Forces 13 101 12 [3,1,0,7,10,0,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244546 : Forces 13 101 12 [3,1,11,7,10,0,5,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step340612 : Forces 13 101 13 [3,1,0,7,10,11,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340613 : Forces 13 101 13 [3,1,12,7,10,11,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340614 : Forces 13 101 13 [3,1,0,7,10,11,5,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step399410 : Forces 13 101 14 [3,1,0,7,10,11,5,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399411 : Forces 13 101 14 [3,1,13,7,10,11,5,9,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399412 : Forces 13 101 14 [3,1,0,7,10,11,5,9,13,12,6,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step340615 : Forces 13 101 13 [3,1,0,7,10,11,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step399410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244547 : Forces 13 101 12 [3,1,0,7,10,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step340612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340614⟩, step340615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340616 : Forces 13 101 13 [3,1,0,7,10,0,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340617 : Forces 13 101 13 [3,1,12,7,10,0,5,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step340618 : Forces 13 101 13 [3,1,0,7,10,12,5,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step340619 : Forces 13 101 13 [3,1,0,7,10,0,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244548 : Forces 13 101 12 [3,1,0,7,10,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step340616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340617⟩, True.intro⟩, True.intro⟩, step340618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244549 : Forces 13 101 12 [3,1,0,7,10,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160242 : Forces 13 101 11 [3,1,0,7,10,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step244545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244546⟩, True.intro⟩, True.intro⟩, step244547⟩, True.intro⟩, True.intro⟩, step244548⟩, step244549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244550 : Forces 13 101 12 [3,1,0,7,0,10,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244551 : Forces 13 101 12 [3,1,11,7,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340620 : Forces 13 101 13 [3,1,0,7,11,10,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340621 : Forces 13 101 13 [3,1,12,7,11,10,5,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step340622 : Forces 13 101 13 [3,1,0,7,11,10,5,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step340623 : Forces 13 101 13 [3,1,0,7,11,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244552 : Forces 13 101 12 [3,1,0,7,11,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step340620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340622⟩, step340623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340624 : Forces 13 101 13 [3,1,0,7,0,10,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340625 : Forces 13 101 13 [3,1,12,7,0,10,5,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step399413 : Forces 13 101 14 [3,1,0,7,12,10,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399414 : Forces 13 101 14 [3,1,13,7,12,10,5,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step399415 : Forces 13 101 14 [3,1,0,7,12,10,5,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340626 : Forces 13 101 13 [3,1,0,7,12,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step399413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340627 : Forces 13 101 13 [3,1,0,7,0,10,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244553 : Forces 13 101 12 [3,1,0,7,0,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step340624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340625⟩, True.intro⟩, step340626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340628 : Forces 13 101 13 [3,1,0,7,0,10,5,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step340629 : Forces 13 101 13 [3,1,12,7,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340630 : Forces 13 101 13 [3,1,0,7,12,10,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399416 : Forces 13 101 14 [3,1,0,7,0,10,5,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399417 : Forces 13 101 14 [3,1,13,7,0,10,5,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399418 : Forces 13 101 14 [3,1,0,7,13,10,5,9,12,11,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step340631 : Forces 13 101 13 [3,1,0,7,0,10,5,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step399416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399417⟩, True.intro⟩, step399418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244554 : Forces 13 101 12 [3,1,0,7,0,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step340628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340629⟩, True.intro⟩, step340630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160243 : Forces 13 101 11 [3,1,0,7,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step244550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244551⟩, True.intro⟩, step244552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244553⟩, step244554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244555 : Forces 13 101 12 [3,1,0,7,0,0,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244556 : Forces 13 101 12 [3,1,11,7,0,0,5,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step340632 : Forces 13 101 13 [3,1,0,7,11,0,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340633 : Forces 13 101 13 [3,1,12,7,11,0,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step399419 : Forces 13 101 14 [3,1,0,7,11,12,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399420 : Forces 13 101 14 [3,1,13,7,11,12,5,9,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step399421 : Forces 13 101 14 [3,1,0,7,11,12,5,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340634 : Forces 13 101 13 [3,1,0,7,11,12,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step399419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340635 : Forces 13 101 13 [3,1,0,7,11,0,5,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244557 : Forces 13 101 12 [3,1,0,7,11,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step340632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340633⟩, True.intro⟩, True.intro⟩, step340634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340636 : Forces 13 101 13 [3,1,0,7,0,11,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340637 : Forces 13 101 13 [3,1,12,7,0,11,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step340638 : Forces 13 101 13 [3,1,0,7,12,11,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step399422 : Forces 13 101 14 [3,1,0,7,0,11,5,9,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399423 : Forces 13 101 14 [3,1,13,7,0,11,5,9,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399424 : Forces 13 101 14 [3,1,0,7,13,11,5,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step340639 : Forces 13 101 13 [3,1,0,7,0,11,5,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step399422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399423⟩, True.intro⟩, step399424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244558 : Forces 13 101 12 [3,1,0,7,0,11,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step340636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340637⟩, True.intro⟩, step340638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244559 : Forces 13 101 12 [3,1,0,7,0,0,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step160244 : Forces 13 101 11 [3,1,0,7,0,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step244555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244556⟩, True.intro⟩, step244557⟩, step244558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244560 : Forces 13 101 12 [3,1,0,7,0,0,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244561 : Forces 13 101 12 [3,1,11,7,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step244562 : Forces 13 101 12 [3,1,0,7,11,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244563 : Forces 13 101 12 [3,1,0,7,0,11,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step244564 : Forces 13 101 12 [3,1,0,7,0,0,5,9,11,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step160245 : Forces 13 101 11 [3,1,0,7,0,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step244560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244561⟩, True.intro⟩, step244562⟩, step244563⟩, True.intro⟩, True.intro⟩, step244564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95725 : Forces 13 101 10 [3,1,0,7,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step160240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160241⟩, True.intro⟩, step160242⟩, step160243⟩, True.intro⟩, True.intro⟩, step160244⟩, step160245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160246 : Forces 13 101 11 [3,1,0,7,0,0,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step160247 : Forces 13 101 11 [3,1,10,7,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step244565 : Forces 13 101 12 [3,1,0,7,10,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244566 : Forces 13 101 12 [3,1,11,7,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step340640 : Forces 13 101 13 [3,1,0,7,10,11,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340641 : Forces 13 101 13 [3,1,12,7,10,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340642 : Forces 13 101 13 [3,1,0,7,10,11,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step340643 : Forces 13 101 13 [3,1,0,7,10,11,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step244567 : Forces 13 101 12 [3,1,0,7,10,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step340640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340642⟩, True.intro⟩, step340643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340644 : Forces 13 101 13 [3,1,0,7,10,0,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340645 : Forces 13 101 13 [3,1,12,7,10,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step340646 : Forces 13 101 13 [3,1,0,7,10,12,5,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step340647 : Forces 13 101 13 [3,1,0,7,10,0,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244568 : Forces 13 101 12 [3,1,0,7,10,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step340644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340645⟩, True.intro⟩, True.intro⟩, step340646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244569 : Forces 13 101 12 [3,1,0,7,10,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160248 : Forces 13 101 11 [3,1,0,7,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step244565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244566⟩, True.intro⟩, True.intro⟩, step244567⟩, True.intro⟩, step244568⟩, True.intro⟩, step244569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244570 : Forces 13 101 12 [3,1,0,7,0,10,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244571 : Forces 13 101 12 [3,1,11,7,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340648 : Forces 13 101 13 [3,1,0,7,11,10,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340649 : Forces 13 101 13 [3,1,12,7,11,10,5,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step340650 : Forces 13 101 13 [3,1,0,7,11,10,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step340651 : Forces 13 101 13 [3,1,0,7,11,10,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244572 : Forces 13 101 12 [3,1,0,7,11,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step340648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340650⟩, True.intro⟩, step340651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340652 : Forces 13 101 13 [3,1,0,7,0,10,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340653 : Forces 13 101 13 [3,1,12,7,0,10,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step399425 : Forces 13 101 14 [3,1,0,7,12,10,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399426 : Forces 13 101 14 [3,1,13,7,12,10,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step399427 : Forces 13 101 14 [3,1,0,7,12,10,5,11,9,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340654 : Forces 13 101 13 [3,1,0,7,12,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step399425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340655 : Forces 13 101 13 [3,1,0,7,0,10,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244573 : Forces 13 101 12 [3,1,0,7,0,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step340652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340653⟩, True.intro⟩, step340654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340656 : Forces 13 101 13 [3,1,0,7,0,10,5,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340657 : Forces 13 101 13 [3,1,12,7,0,10,5,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340658 : Forces 13 101 13 [3,1,0,7,12,10,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step340659 : Forces 13 101 13 [3,1,0,7,0,10,5,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244574 : Forces 13 101 12 [3,1,0,7,0,10,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step340656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340657⟩, True.intro⟩, step340658⟩, True.intro⟩, True.intro⟩, step340659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160249 : Forces 13 101 11 [3,1,0,7,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step244570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244571⟩, True.intro⟩, step244572⟩, True.intro⟩, True.intro⟩, step244573⟩, True.intro⟩, step244574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244575 : Forces 13 101 12 [3,1,0,7,0,0,5,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244576 : Forces 13 101 12 [3,1,11,7,0,0,5,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step340660 : Forces 13 101 13 [3,1,0,7,11,0,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340661 : Forces 13 101 13 [3,1,12,7,11,0,5,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step399428 : Forces 13 101 14 [3,1,0,7,11,12,5,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399429 : Forces 13 101 14 [3,1,13,7,11,12,5,10,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step399430 : Forces 13 101 14 [3,1,0,7,11,12,5,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340662 : Forces 13 101 13 [3,1,0,7,11,12,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step399428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340663 : Forces 13 101 13 [3,1,0,7,11,0,5,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step244577 : Forces 13 101 12 [3,1,0,7,11,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step340660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340661⟩, True.intro⟩, True.intro⟩, step340662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340664 : Forces 13 101 13 [3,1,0,7,0,11,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340665 : Forces 13 101 13 [3,1,12,7,0,11,5,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step340666 : Forces 13 101 13 [3,1,0,7,12,11,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step399431 : Forces 13 101 14 [3,1,0,7,0,11,5,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step399432 : Forces 13 101 14 [3,1,13,7,0,11,5,10,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399433 : Forces 13 101 14 [3,1,0,7,13,11,5,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step340667 : Forces 13 101 13 [3,1,0,7,0,11,5,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step399431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399432⟩, True.intro⟩, step399433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244578 : Forces 13 101 12 [3,1,0,7,0,11,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step340664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340665⟩, True.intro⟩, step340666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244579 : Forces 13 101 12 [3,1,0,7,0,0,5,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step160250 : Forces 13 101 11 [3,1,0,7,0,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step244575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244576⟩, True.intro⟩, step244577⟩, step244578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244580 : Forces 13 101 12 [3,1,0,7,0,0,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244581 : Forces 13 101 12 [3,1,11,7,0,0,5,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step244582 : Forces 13 101 12 [3,1,0,7,11,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244583 : Forces 13 101 12 [3,1,0,7,0,11,5,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step244584 : Forces 13 101 12 [3,1,0,7,0,0,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step160251 : Forces 13 101 11 [3,1,0,7,0,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step244580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244581⟩, True.intro⟩, step244582⟩, step244583⟩, True.intro⟩, step244584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95726 : Forces 13 101 10 [3,1,0,7,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step160246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160247⟩, True.intro⟩, step160248⟩, step160249⟩, True.intro⟩, step160250⟩, True.intro⟩, step160251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160252 : Forces 13 101 11 [3,1,0,7,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step160253 : Forces 13 101 11 [3,1,10,7,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step160254 : Forces 13 101 11 [3,1,0,7,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160255 : Forces 13 101 11 [3,1,0,7,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160256 : Forces 13 101 11 [3,1,0,7,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step244585 : Forces 13 101 12 [3,1,0,7,0,0,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244586 : Forces 13 101 12 [3,1,11,7,0,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step340668 : Forces 13 101 13 [3,1,0,7,11,0,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340669 : Forces 13 101 13 [3,1,12,7,11,0,5,0,10,9,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step340670 : Forces 13 101 13 [3,1,0,7,11,12,5,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340671 : Forces 13 101 13 [3,1,0,7,11,0,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244587 : Forces 13 101 12 [3,1,0,7,11,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step340668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340669⟩, True.intro⟩, True.intro⟩, step340670⟩, True.intro⟩, step340671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340672 : Forces 13 101 13 [3,1,0,7,0,11,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340673 : Forces 13 101 13 [3,1,12,7,0,11,5,0,10,9,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step340674 : Forces 13 101 13 [3,1,0,7,12,11,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step340675 : Forces 13 101 13 [3,1,0,7,0,11,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244588 : Forces 13 101 12 [3,1,0,7,0,11,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step340672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340673⟩, True.intro⟩, step340674⟩, True.intro⟩, True.intro⟩, step340675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244589 : Forces 13 101 12 [3,1,0,7,0,0,5,11,10,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step160257 : Forces 13 101 11 [3,1,0,7,0,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step244585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244586⟩, True.intro⟩, step244587⟩, step244588⟩, True.intro⟩, step244589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95727 : Forces 13 101 10 [3,1,0,7,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step160252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160253⟩, True.intro⟩, step160254⟩, step160255⟩, True.intro⟩, step160256⟩, step160257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46661 : Forces 13 101 9 [3,1,0,7,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step95721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95722⟩, True.intro⟩, step95723⟩, step95724⟩, True.intro⟩, step95725⟩, step95726⟩, step95727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20397 : Forces 13 101 8 [3,1,0,7,0,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46661
  decide +kernel

end Pure13L101
