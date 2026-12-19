import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95735 : Forces 13 101 10 [3,1,0,0,0,7,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step95736 : Forces 13 101 10 [3,1,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x32ca64a0e21061e68841842082102),(1428,p 0x154d121071a2108)] ?_
  decide +kernel

theorem step160288 : Forces 13 101 11 [3,1,0,9,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step160289 : Forces 13 101 11 [3,1,10,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step244666 : Forces 13 101 12 [3,1,0,9,10,7,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244667 : Forces 13 101 12 [3,1,11,9,10,7,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399472 : Forces 13 101 14 [3,1,0,9,10,7,5,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399473 : Forces 13 101 14 [3,1,13,9,10,7,5,11,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step430395 : Forces 13 101 15 [3,1,0,9,10,7,5,11,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430396 : Forces 13 101 15 [3,1,14,9,10,7,5,11,13,0,6,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step430397 : Forces 13 101 15 [3,1,0,9,10,7,5,11,13,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step399474 : Forces 13 101 14 [3,1,0,9,10,7,5,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step430395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399475 : Forces 13 101 14 [3,1,0,9,10,7,5,11,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340778 : Forces 13 101 13 [3,1,0,9,10,7,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step399472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399474⟩, step399475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244668 : Forces 13 101 12 [3,1,0,9,10,7,5,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340778
  decide +kernel

theorem step399476 : Forces 13 101 14 [3,1,0,9,10,7,5,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399477 : Forces 13 101 14 [3,1,13,9,10,7,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step430398 : Forces 13 101 15 [3,1,0,9,10,7,5,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430399 : Forces 13 101 15 [3,1,14,9,10,7,5,13,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step430400 : Forces 13 101 15 [3,1,0,9,10,7,5,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step399478 : Forces 13 101 14 [3,1,0,9,10,7,5,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step430398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399479 : Forces 13 101 14 [3,1,0,9,10,7,5,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340779 : Forces 13 101 13 [3,1,0,9,10,7,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step399476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399478⟩, True.intro⟩, step399479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244669 : Forces 13 101 12 [3,1,0,9,10,7,5,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340779
  decide +kernel

theorem step244670 : Forces 13 101 12 [3,1,0,9,10,7,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160290 : Forces 13 101 11 [3,1,0,9,10,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step244666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244668⟩, step244669⟩, step244670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244671 : Forces 13 101 12 [3,1,0,9,0,7,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244672 : Forces 13 101 12 [3,1,11,9,0,7,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step399480 : Forces 13 101 14 [3,1,0,9,11,7,5,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399481 : Forces 13 101 14 [3,1,13,9,11,7,5,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step399482 : Forces 13 101 14 [3,1,0,9,11,7,5,10,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step430401 : Forces 13 101 15 [3,1,0,9,11,7,5,10,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430402 : Forces 13 101 15 [3,1,14,9,11,7,5,10,0,13,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step430403 : Forces 13 101 15 [3,1,0,9,11,7,5,10,14,13,6,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step399483 : Forces 13 101 14 [3,1,0,9,11,7,5,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step430401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340780 : Forces 13 101 13 [3,1,0,9,11,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step399480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399482⟩, step399483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244673 : Forces 13 101 12 [3,1,0,9,11,7,5,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340780
  decide +kernel

theorem step399484 : Forces 13 101 14 [3,1,0,9,0,7,5,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399485 : Forces 13 101 14 [3,1,13,9,0,7,5,10,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step399486 : Forces 13 101 14 [3,1,0,9,13,7,5,10,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step399487 : Forces 13 101 14 [3,1,0,9,0,7,5,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340781 : Forces 13 101 13 [3,1,0,9,0,7,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step399484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399485⟩, True.intro⟩, step399486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244674 : Forces 13 101 12 [3,1,0,9,0,7,5,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340781
  decide +kernel

theorem step399488 : Forces 13 101 14 [3,1,0,9,0,7,5,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399489 : Forces 13 101 14 [3,1,13,9,0,7,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399490 : Forces 13 101 14 [3,1,0,9,13,7,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step430404 : Forces 13 101 15 [3,1,0,9,0,7,5,10,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430405 : Forces 13 101 15 [3,1,14,9,0,7,5,10,13,11,6,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step430406 : Forces 13 101 15 [3,1,0,9,14,7,5,10,13,11,6,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step399491 : Forces 13 101 14 [3,1,0,9,0,7,5,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step430404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430405⟩, True.intro⟩, step430406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340782 : Forces 13 101 13 [3,1,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step399488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399489⟩, True.intro⟩, step399490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244675 : Forces 13 101 12 [3,1,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step340782
  decide +kernel

theorem step160291 : Forces 13 101 11 [3,1,0,9,0,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step244671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244672⟩, True.intro⟩, step244673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244674⟩, step244675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244676 : Forces 13 101 12 [3,1,0,9,0,7,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244677 : Forces 13 101 12 [3,1,11,9,0,7,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399492 : Forces 13 101 14 [3,1,0,9,11,7,5,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399493 : Forces 13 101 14 [3,1,13,9,11,7,5,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step399494 : Forces 13 101 14 [3,1,0,9,11,7,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step399495 : Forces 13 101 14 [3,1,0,9,11,7,5,0,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step340783 : Forces 13 101 13 [3,1,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step399492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399494⟩, True.intro⟩, step399495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244678 : Forces 13 101 12 [3,1,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340783
  decide +kernel

theorem step399496 : Forces 13 101 14 [3,1,0,9,0,7,5,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399497 : Forces 13 101 14 [3,1,13,9,0,7,5,11,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step430407 : Forces 13 101 15 [3,1,0,9,13,7,5,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430408 : Forces 13 101 15 [3,1,14,9,13,7,5,11,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step430409 : Forces 13 101 15 [3,1,0,9,13,7,5,11,10,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step399498 : Forces 13 101 14 [3,1,0,9,13,7,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step430407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399499 : Forces 13 101 14 [3,1,0,9,0,7,5,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340784 : Forces 13 101 13 [3,1,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step399496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399497⟩, True.intro⟩, step399498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244679 : Forces 13 101 12 [3,1,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340784
  decide +kernel

theorem step399500 : Forces 13 101 14 [3,1,0,9,0,7,5,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399501 : Forces 13 101 14 [3,1,13,9,0,7,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399502 : Forces 13 101 14 [3,1,0,9,13,7,5,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430410 : Forces 13 101 15 [3,1,0,9,0,7,5,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430411 : Forces 13 101 15 [3,1,14,9,0,7,5,13,10,11,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step430412 : Forces 13 101 15 [3,1,0,9,14,7,5,13,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step399503 : Forces 13 101 14 [3,1,0,9,0,7,5,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step430410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430411⟩, True.intro⟩, step430412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340785 : Forces 13 101 13 [3,1,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step399500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399501⟩, True.intro⟩, step399502⟩, True.intro⟩, True.intro⟩, step399503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244680 : Forces 13 101 12 [3,1,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine advance 5 7 ?_ step340785
  decide +kernel

theorem step160292 : Forces 13 101 11 [3,1,0,9,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step244676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244677⟩, True.intro⟩, step244678⟩, True.intro⟩, True.intro⟩, step244679⟩, True.intro⟩, step244680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244681 : Forces 13 101 12 [3,1,0,9,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244682 : Forces 13 101 12 [3,1,11,9,0,7,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step244683 : Forces 13 101 12 [3,1,0,9,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step244684 : Forces 13 101 12 [3,1,0,9,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step399504 : Forces 13 101 14 [3,1,0,9,0,7,5,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399505 : Forces 13 101 14 [3,1,13,9,0,7,5,0,11,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x26420e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step399506 : Forces 13 101 14 [3,1,0,9,13,7,5,0,11,10,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step399507 : Forces 13 101 14 [3,1,0,9,0,7,5,13,11,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step340786 : Forces 13 101 13 [3,1,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step399504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399505⟩, True.intro⟩, step399506⟩, True.intro⟩, True.intro⟩, step399507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244685 : Forces 13 101 12 [3,1,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine advance 5 7 ?_ step340786
  decide +kernel

theorem step160293 : Forces 13 101 11 [3,1,0,9,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step244681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244682⟩, True.intro⟩, step244683⟩, True.intro⟩, True.intro⟩, step244684⟩, step244685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95737 : Forces 13 101 10 [3,1,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step160288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160289⟩, True.intro⟩, step160290⟩, True.intro⟩, True.intro⟩, step160291⟩, step160292⟩, step160293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160294 : Forces 13 101 11 [3,1,0,0,9,7,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step160295 : Forces 13 101 11 [3,1,10,0,9,7,5,0,0,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x19653250710830841478a41852082902),(1818,p 0x5d344841c2108),(1818,p 0x174c84202108),(1818,p 0x4c84202108),(1818,p 0x4a52)] ?_
  decide +kernel

theorem step244686 : Forces 13 101 12 [3,1,0,10,9,7,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244687 : Forces 13 101 12 [3,1,11,10,9,7,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step244688 : Forces 13 101 12 [3,1,0,10,9,7,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step399508 : Forces 13 101 14 [3,1,0,10,9,7,5,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399509 : Forces 13 101 14 [3,1,13,10,9,7,5,0,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430413 : Forces 13 101 15 [3,1,0,10,9,7,5,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430414 : Forces 13 101 15 [3,1,14,10,9,7,5,13,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step430415 : Forces 13 101 15 [3,1,0,10,9,7,5,13,11,14,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step399510 : Forces 13 101 14 [3,1,0,10,9,7,5,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step430413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399511 : Forces 13 101 14 [3,1,0,10,9,7,5,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step340787 : Forces 13 101 13 [3,1,0,10,9,7,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step399508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399510⟩, True.intro⟩, step399511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244689 : Forces 13 101 12 [3,1,0,10,9,7,5,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340787
  decide +kernel

theorem step244690 : Forces 13 101 12 [3,1,0,10,9,7,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160296 : Forces 13 101 11 [3,1,0,10,9,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step244686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244688⟩, step244689⟩, step244690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244691 : Forces 13 101 12 [3,1,0,0,9,7,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244692 : Forces 13 101 12 [3,1,11,0,9,7,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step399512 : Forces 13 101 14 [3,1,0,11,9,7,5,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399513 : Forces 13 101 14 [3,1,13,11,9,7,5,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step430416 : Forces 13 101 15 [3,1,0,11,9,7,5,10,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430417 : Forces 13 101 15 [3,1,14,11,9,7,5,10,13,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step430418 : Forces 13 101 15 [3,1,0,11,9,7,5,10,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step399514 : Forces 13 101 14 [3,1,0,11,9,7,5,10,13,0,6,2] [] Required := by
  refine splitGap ?_ step430416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399515 : Forces 13 101 14 [3,1,0,11,9,7,5,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step340788 : Forces 13 101 13 [3,1,0,11,9,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step399512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399514⟩, step399515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244693 : Forces 13 101 12 [3,1,0,11,9,7,5,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340788
  decide +kernel

theorem step244694 : Forces 13 101 12 [3,1,0,0,9,7,5,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step244695 : Forces 13 101 12 [3,1,0,0,9,7,5,10,0,11,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step160297 : Forces 13 101 11 [3,1,0,0,9,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step244691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244692⟩, step244693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244694⟩, step244695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244696 : Forces 13 101 12 [3,1,0,0,9,7,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244697 : Forces 13 101 12 [3,1,11,0,9,7,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399516 : Forces 13 101 14 [3,1,0,11,9,7,5,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399517 : Forces 13 101 14 [3,1,13,11,9,7,5,0,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step430419 : Forces 13 101 15 [3,1,0,11,9,7,5,13,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430420 : Forces 13 101 15 [3,1,14,11,9,7,5,13,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step430421 : Forces 13 101 15 [3,1,0,11,9,7,5,13,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step399518 : Forces 13 101 14 [3,1,0,11,9,7,5,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step430419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399519 : Forces 13 101 14 [3,1,0,11,9,7,5,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step340789 : Forces 13 101 13 [3,1,0,11,9,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step399516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399518⟩, True.intro⟩, step399519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244698 : Forces 13 101 12 [3,1,0,11,9,7,5,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340789
  decide +kernel

theorem step244699 : Forces 13 101 12 [3,1,0,0,9,7,5,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step244700 : Forces 13 101 12 [3,1,0,0,9,7,5,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step160298 : Forces 13 101 11 [3,1,0,0,9,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step244696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244697⟩, step244698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244699⟩, True.intro⟩, step244700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160299 : Forces 13 101 11 [3,1,0,0,9,7,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step95738 : Forces 13 101 10 [3,1,0,0,9,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step160294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160295⟩, step160296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160297⟩, step160298⟩, step160299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160300 : Forces 13 101 11 [3,1,0,0,0,7,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160301 : Forces 13 101 11 [3,1,10,0,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step244701 : Forces 13 101 12 [3,1,0,10,0,7,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244702 : Forces 13 101 12 [3,1,11,10,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step244703 : Forces 13 101 12 [3,1,0,10,11,7,5,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step399520 : Forces 13 101 14 [3,1,0,10,0,7,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399521 : Forces 13 101 14 [3,1,13,10,0,7,5,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step399522 : Forces 13 101 14 [3,1,0,10,13,7,5,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step399523 : Forces 13 101 14 [3,1,0,10,0,7,5,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340790 : Forces 13 101 13 [3,1,0,10,0,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step399520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399521⟩, True.intro⟩, step399522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244704 : Forces 13 101 12 [3,1,0,10,0,7,5,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340790
  decide +kernel

theorem step399524 : Forces 13 101 14 [3,1,0,10,0,7,5,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399525 : Forces 13 101 14 [3,1,13,10,0,7,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step443703 : Forces 13 101 16 [3,1,0,10,13,7,5,9,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443704 : Forces 13 101 16 [3,1,15,10,13,7,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step443705 : Forces 13 101 16 [3,1,0,10,13,7,5,9,15,11,6,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step430422 : Forces 13 101 15 [3,1,0,10,13,7,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step443703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399526 : Forces 13 101 14 [3,1,0,10,13,7,5,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step430422
  decide +kernel

theorem step443706 : Forces 13 101 16 [3,1,0,10,0,7,5,9,13,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443707 : Forces 13 101 16 [3,1,15,10,0,7,5,9,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step443708 : Forces 13 101 16 [3,1,0,10,15,7,5,9,13,11,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step430423 : Forces 13 101 15 [3,1,0,10,0,7,5,9,13,11,6,2] [] Required := by
  refine splitGap ?_ step443706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443707⟩, True.intro⟩, step443708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399527 : Forces 13 101 14 [3,1,0,10,0,7,5,9,13,11,6,2] [] Required := by
  refine advance 6 8 ?_ step430423
  decide +kernel

theorem step340791 : Forces 13 101 13 [3,1,0,10,0,7,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step399524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399525⟩, True.intro⟩, step399526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244705 : Forces 13 101 12 [3,1,0,10,0,7,5,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step340791
  decide +kernel

theorem step160302 : Forces 13 101 11 [3,1,0,10,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step244701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244702⟩, True.intro⟩, step244703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244704⟩, step244705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244706 : Forces 13 101 12 [3,1,0,0,10,7,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244707 : Forces 13 101 12 [3,1,11,0,10,7,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step244708 : Forces 13 101 12 [3,1,0,11,10,7,5,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step399528 : Forces 13 101 14 [3,1,0,0,10,7,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399529 : Forces 13 101 14 [3,1,13,0,10,7,5,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step443709 : Forces 13 101 16 [3,1,0,13,10,7,5,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443710 : Forces 13 101 16 [3,1,15,13,10,7,5,9,11,0,6,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step443711 : Forces 13 101 16 [3,1,0,13,10,7,5,9,11,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step430424 : Forces 13 101 15 [3,1,0,13,10,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step443709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399530 : Forces 13 101 14 [3,1,0,13,10,7,5,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step430424
  decide +kernel

theorem step399531 : Forces 13 101 14 [3,1,0,0,10,7,5,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340792 : Forces 13 101 13 [3,1,0,0,10,7,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step399528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399529⟩, step399530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244709 : Forces 13 101 12 [3,1,0,0,10,7,5,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340792
  decide +kernel

theorem step244710 : Forces 13 101 12 [3,1,0,0,10,7,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160303 : Forces 13 101 11 [3,1,0,0,10,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step244706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244707⟩, step244708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244709⟩, step244710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244711 : Forces 13 101 12 [3,1,0,0,0,7,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244712 : Forces 13 101 12 [3,1,11,0,0,7,5,9,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399532 : Forces 13 101 14 [3,1,0,11,0,7,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399533 : Forces 13 101 14 [3,1,13,11,0,7,5,9,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step399534 : Forces 13 101 14 [3,1,0,11,13,7,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step399535 : Forces 13 101 14 [3,1,0,11,0,7,5,9,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340793 : Forces 13 101 13 [3,1,0,11,0,7,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step399532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399533⟩, True.intro⟩, step399534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244713 : Forces 13 101 12 [3,1,0,11,0,7,5,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340793
  decide +kernel

theorem step399536 : Forces 13 101 14 [3,1,0,0,11,7,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399537 : Forces 13 101 14 [3,1,13,0,11,7,5,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step399538 : Forces 13 101 14 [3,1,0,13,11,7,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step399539 : Forces 13 101 14 [3,1,0,0,11,7,5,9,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340794 : Forces 13 101 13 [3,1,0,0,11,7,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step399536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399537⟩, step399538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244714 : Forces 13 101 12 [3,1,0,0,11,7,5,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340794
  decide +kernel

theorem step244715 : Forces 13 101 12 [3,1,0,0,0,7,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step160304 : Forces 13 101 11 [3,1,0,0,0,7,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step244711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244712⟩, step244713⟩, step244714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244716 : Forces 13 101 12 [3,1,0,0,0,7,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step244717 : Forces 13 101 12 [3,1,11,0,0,7,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399540 : Forces 13 101 14 [3,1,0,11,0,7,5,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399541 : Forces 13 101 14 [3,1,13,11,0,7,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step443712 : Forces 13 101 16 [3,1,0,11,13,7,5,9,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443713 : Forces 13 101 16 [3,1,15,11,13,7,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443714 : Forces 13 101 16 [3,1,0,11,13,7,5,9,15,10,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step430425 : Forces 13 101 15 [3,1,0,11,13,7,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step443712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399542 : Forces 13 101 14 [3,1,0,11,13,7,5,9,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step430425
  decide +kernel

theorem step443715 : Forces 13 101 16 [3,1,0,11,0,7,5,9,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443716 : Forces 13 101 16 [3,1,15,11,0,7,5,9,13,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443717 : Forces 13 101 16 [3,1,0,11,15,7,5,9,13,10,6,2] [] Required := by
  refine collision 3 7 7 11 38 ?_
  decide +kernel

theorem step430426 : Forces 13 101 15 [3,1,0,11,0,7,5,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step443715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443716⟩, True.intro⟩, step443717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399543 : Forces 13 101 14 [3,1,0,11,0,7,5,9,13,10,6,2] [] Required := by
  refine advance 6 8 ?_ step430426
  decide +kernel

theorem step340795 : Forces 13 101 13 [3,1,0,11,0,7,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step399540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399541⟩, True.intro⟩, step399542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244718 : Forces 13 101 12 [3,1,0,11,0,7,5,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step340795
  decide +kernel

theorem step244719 : Forces 13 101 12 [3,1,0,0,11,7,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step244720 : Forces 13 101 12 [3,1,0,0,0,7,5,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step160305 : Forces 13 101 11 [3,1,0,0,0,7,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step244716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244717⟩, step244718⟩, step244719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95739 : Forces 13 101 10 [3,1,0,0,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step160300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160301⟩, step160302⟩, step160303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160304⟩, step160305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160306 : Forces 13 101 11 [3,1,0,0,0,7,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step160307 : Forces 13 101 11 [3,1,10,0,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step244721 : Forces 13 101 12 [3,1,0,10,0,7,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244722 : Forces 13 101 12 [3,1,11,10,0,7,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399544 : Forces 13 101 14 [3,1,0,10,11,7,5,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399545 : Forces 13 101 14 [3,1,13,10,11,7,5,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step399546 : Forces 13 101 14 [3,1,0,10,11,7,5,13,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399547 : Forces 13 101 14 [3,1,0,10,11,7,5,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340796 : Forces 13 101 13 [3,1,0,10,11,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step399544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399546⟩, True.intro⟩, step399547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244723 : Forces 13 101 12 [3,1,0,10,11,7,5,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340796
  decide +kernel

theorem step399548 : Forces 13 101 14 [3,1,0,10,0,7,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399549 : Forces 13 101 14 [3,1,13,10,0,7,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step399550 : Forces 13 101 14 [3,1,0,10,13,7,5,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step430427 : Forces 13 101 15 [3,1,0,10,0,7,5,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430428 : Forces 13 101 15 [3,1,14,10,0,7,5,11,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step430429 : Forces 13 101 15 [3,1,0,10,14,7,5,11,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step399551 : Forces 13 101 14 [3,1,0,10,0,7,5,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step430427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430428⟩, True.intro⟩, step430429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340797 : Forces 13 101 13 [3,1,0,10,0,7,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step399548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399549⟩, True.intro⟩, step399550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244724 : Forces 13 101 12 [3,1,0,10,0,7,5,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340797
  decide +kernel

theorem step399552 : Forces 13 101 14 [3,1,0,10,0,7,5,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399553 : Forces 13 101 14 [3,1,13,10,0,7,5,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399554 : Forces 13 101 14 [3,1,0,10,13,7,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step430430 : Forces 13 101 15 [3,1,0,10,0,7,5,13,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430431 : Forces 13 101 15 [3,1,14,10,0,7,5,13,9,11,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step430432 : Forces 13 101 15 [3,1,0,10,14,7,5,13,9,11,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step399555 : Forces 13 101 14 [3,1,0,10,0,7,5,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step430430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430431⟩, True.intro⟩, step430432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340798 : Forces 13 101 13 [3,1,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step399552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399553⟩, True.intro⟩, step399554⟩, True.intro⟩, True.intro⟩, step399555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244725 : Forces 13 101 12 [3,1,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step340798
  decide +kernel

theorem step160308 : Forces 13 101 11 [3,1,0,10,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step244721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244722⟩, True.intro⟩, step244723⟩, True.intro⟩, True.intro⟩, step244724⟩, True.intro⟩, step244725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244726 : Forces 13 101 12 [3,1,0,0,10,7,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244727 : Forces 13 101 12 [3,1,11,0,10,7,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399556 : Forces 13 101 14 [3,1,0,11,10,7,5,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399557 : Forces 13 101 14 [3,1,13,11,10,7,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step399558 : Forces 13 101 14 [3,1,0,11,10,7,5,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step399559 : Forces 13 101 14 [3,1,0,11,10,7,5,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340799 : Forces 13 101 13 [3,1,0,11,10,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step399556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399558⟩, True.intro⟩, step399559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244728 : Forces 13 101 12 [3,1,0,11,10,7,5,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340799
  decide +kernel

theorem step399560 : Forces 13 101 14 [3,1,0,0,10,7,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399561 : Forces 13 101 14 [3,1,13,0,10,7,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step399562 : Forces 13 101 14 [3,1,0,13,10,7,5,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399563 : Forces 13 101 14 [3,1,0,0,10,7,5,11,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step340800 : Forces 13 101 13 [3,1,0,0,10,7,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step399560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399561⟩, step399562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244729 : Forces 13 101 12 [3,1,0,0,10,7,5,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340800
  decide +kernel

theorem step244730 : Forces 13 101 12 [3,1,0,0,10,7,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160309 : Forces 13 101 11 [3,1,0,0,10,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step244726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244727⟩, step244728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244729⟩, True.intro⟩, step244730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244731 : Forces 13 101 12 [3,1,0,0,0,7,5,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244732 : Forces 13 101 12 [3,1,11,0,0,7,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step399564 : Forces 13 101 14 [3,1,0,11,0,7,5,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399565 : Forces 13 101 14 [3,1,13,11,0,7,5,10,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step399566 : Forces 13 101 14 [3,1,0,11,13,7,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step399567 : Forces 13 101 14 [3,1,0,11,0,7,5,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340801 : Forces 13 101 13 [3,1,0,11,0,7,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step399564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399565⟩, True.intro⟩, step399566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244733 : Forces 13 101 12 [3,1,0,11,0,7,5,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340801
  decide +kernel

theorem step399568 : Forces 13 101 14 [3,1,0,0,11,7,5,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399569 : Forces 13 101 14 [3,1,13,0,11,7,5,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step399570 : Forces 13 101 14 [3,1,0,13,11,7,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step399571 : Forces 13 101 14 [3,1,0,0,11,7,5,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340802 : Forces 13 101 13 [3,1,0,0,11,7,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step399568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399569⟩, step399570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244734 : Forces 13 101 12 [3,1,0,0,11,7,5,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step340802
  decide +kernel

theorem step244735 : Forces 13 101 12 [3,1,0,0,0,7,5,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step160310 : Forces 13 101 11 [3,1,0,0,0,7,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step244731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244732⟩, step244733⟩, step244734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244736 : Forces 13 101 12 [3,1,0,0,0,7,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step244737 : Forces 13 101 12 [3,1,11,0,0,7,5,0,9,10,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399572 : Forces 13 101 14 [3,1,0,11,0,7,5,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399573 : Forces 13 101 14 [3,1,13,11,0,7,5,0,9,10,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step399574 : Forces 13 101 14 [3,1,0,11,13,7,5,0,9,10,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step399575 : Forces 13 101 14 [3,1,0,11,0,7,5,13,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step340803 : Forces 13 101 13 [3,1,0,11,0,7,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step399572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399573⟩, True.intro⟩, step399574⟩, True.intro⟩, True.intro⟩, step399575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244738 : Forces 13 101 12 [3,1,0,11,0,7,5,0,9,10,6,2] [] Required := by
  refine advance 5 7 ?_ step340803
  decide +kernel

theorem step244739 : Forces 13 101 12 [3,1,0,0,11,7,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step244740 : Forces 13 101 12 [3,1,0,0,0,7,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step160311 : Forces 13 101 11 [3,1,0,0,0,7,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step244736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244737⟩, step244738⟩, step244739⟩, True.intro⟩, True.intro⟩, step244740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95740 : Forces 13 101 10 [3,1,0,0,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step160306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160307⟩, step160308⟩, step160309⟩, True.intro⟩, True.intro⟩, step160310⟩, True.intro⟩, step160311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160312 : Forces 13 101 11 [3,1,0,0,0,7,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step160313 : Forces 13 101 11 [3,1,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 2 [(2,p 0x2529162108)] ?_
  decide +kernel

theorem step244741 : Forces 13 101 12 [3,1,0,10,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244742 : Forces 13 101 12 [3,1,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step399576 : Forces 13 101 14 [3,1,0,10,11,7,5,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step399577 : Forces 13 101 14 [3,1,13,10,11,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399578 : Forces 13 101 14 [3,1,0,10,11,7,5,13,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399579 : Forces 13 101 14 [3,1,0,10,11,7,5,0,13,9,6,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step340804 : Forces 13 101 13 [3,1,0,10,11,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step399576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399578⟩, step399579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244743 : Forces 13 101 12 [3,1,0,10,11,7,5,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step340804
  decide +kernel

theorem step399580 : Forces 13 101 14 [3,1,0,10,0,7,5,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399581 : Forces 13 101 14 [3,1,13,10,0,7,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399582 : Forces 13 101 14 [3,1,0,10,13,7,5,11,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step430433 : Forces 13 101 15 [3,1,0,10,0,7,5,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430434 : Forces 13 101 15 [3,1,14,10,0,7,5,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430435 : Forces 13 101 15 [3,1,0,10,14,7,5,11,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step399583 : Forces 13 101 14 [3,1,0,10,0,7,5,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step430433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430434⟩, True.intro⟩, step430435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340805 : Forces 13 101 13 [3,1,0,10,0,7,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step399580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399581⟩, True.intro⟩, step399582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244744 : Forces 13 101 12 [3,1,0,10,0,7,5,11,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step340805
  decide +kernel

theorem step399584 : Forces 13 101 14 [3,1,0,10,0,7,5,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399585 : Forces 13 101 14 [3,1,13,10,0,7,5,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399586 : Forces 13 101 14 [3,1,0,10,13,7,5,0,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step430436 : Forces 13 101 15 [3,1,0,10,0,7,5,13,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430437 : Forces 13 101 15 [3,1,14,10,0,7,5,13,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430438 : Forces 13 101 15 [3,1,0,10,14,7,5,13,11,9,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step399587 : Forces 13 101 14 [3,1,0,10,0,7,5,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step430436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430437⟩, True.intro⟩, step430438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340806 : Forces 13 101 13 [3,1,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step399584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399585⟩, True.intro⟩, step399586⟩, True.intro⟩, True.intro⟩, step399587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244745 : Forces 13 101 12 [3,1,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step340806
  decide +kernel

theorem step160314 : Forces 13 101 11 [3,1,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step244741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244742⟩, True.intro⟩, step244743⟩, True.intro⟩, True.intro⟩, step244744⟩, step244745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160315 : Forces 13 101 11 [3,1,0,0,10,7,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160316 : Forces 13 101 11 [3,1,0,0,0,7,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step244746 : Forces 13 101 12 [3,1,0,0,0,7,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step244747 : Forces 13 101 12 [3,1,11,0,0,7,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step399588 : Forces 13 101 14 [3,1,0,11,0,7,5,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399589 : Forces 13 101 14 [3,1,13,11,0,7,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399590 : Forces 13 101 14 [3,1,0,11,13,7,5,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step399591 : Forces 13 101 14 [3,1,0,11,0,7,5,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step340807 : Forces 13 101 13 [3,1,0,11,0,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step399588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399589⟩, True.intro⟩, step399590⟩, True.intro⟩, True.intro⟩, step399591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244748 : Forces 13 101 12 [3,1,0,11,0,7,5,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step340807
  decide +kernel

theorem step399592 : Forces 13 101 14 [3,1,0,0,11,7,5,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step399593 : Forces 13 101 14 [3,1,13,0,11,7,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430439 : Forces 13 101 15 [3,1,0,13,11,7,5,0,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430440 : Forces 13 101 15 [3,1,14,13,11,7,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430441 : Forces 13 101 15 [3,1,0,13,11,7,5,14,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step399594 : Forces 13 101 14 [3,1,0,13,11,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step430439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399595 : Forces 13 101 14 [3,1,0,0,11,7,5,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step340808 : Forces 13 101 13 [3,1,0,0,11,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step399592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399593⟩, step399594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244749 : Forces 13 101 12 [3,1,0,0,11,7,5,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step340808
  decide +kernel

theorem step244750 : Forces 13 101 12 [3,1,0,0,0,7,5,11,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step160317 : Forces 13 101 11 [3,1,0,0,0,7,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step244746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244747⟩, step244748⟩, step244749⟩, True.intro⟩, True.intro⟩, step244750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95741 : Forces 13 101 10 [3,1,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step160312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160313⟩, step160314⟩, step160315⟩, True.intro⟩, True.intro⟩, step160316⟩, step160317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46663 : Forces 13 101 9 [3,1,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step95735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95736⟩, step95737⟩, step95738⟩, True.intro⟩, True.intro⟩, step95739⟩, step95740⟩, step95741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20399 : Forces 13 101 8 [3,1,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46663
  decide +kernel

end Pure13L101
