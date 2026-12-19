import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62866 : Forces 13 101 10 [1,3,0,0,0,8,6,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step62867 : Forces 13 101 10 [1,3,9,0,0,8,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32ba64a0e21061e68841842082102),(1428,p 0x174d121071a2108)] ?_
  decide +kernel

theorem step116353 : Forces 13 101 11 [1,3,0,9,0,8,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116354 : Forces 13 101 11 [1,3,10,9,0,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185423 : Forces 13 101 12 [1,3,0,9,10,8,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185424 : Forces 13 101 12 [1,3,11,9,10,8,6,0,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273604 : Forces 13 101 13 [1,3,0,9,10,8,6,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273605 : Forces 13 101 13 [1,3,12,9,10,8,6,11,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step360344 : Forces 13 101 14 [1,3,0,9,10,8,6,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360345 : Forces 13 101 14 [1,3,13,9,10,8,6,11,12,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360346 : Forces 13 101 14 [1,3,0,9,10,8,6,11,12,13,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step273606 : Forces 13 101 13 [1,3,0,9,10,8,6,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step360344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273607 : Forces 13 101 13 [1,3,0,9,10,8,6,11,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185425 : Forces 13 101 12 [1,3,0,9,10,8,6,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step273604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273606⟩, step273607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273608 : Forces 13 101 13 [1,3,0,9,10,8,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273609 : Forces 13 101 13 [1,3,12,9,10,8,6,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step273610 : Forces 13 101 13 [1,3,0,9,10,8,6,12,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273611 : Forces 13 101 13 [1,3,0,9,10,8,6,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185426 : Forces 13 101 12 [1,3,0,9,10,8,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273610⟩, True.intro⟩, step273611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185427 : Forces 13 101 12 [1,3,0,9,10,8,6,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116355 : Forces 13 101 11 [1,3,0,9,10,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185425⟩, step185426⟩, step185427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185428 : Forces 13 101 12 [1,3,0,9,0,8,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185429 : Forces 13 101 12 [1,3,11,9,0,8,6,10,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step273612 : Forces 13 101 13 [1,3,0,9,11,8,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273613 : Forces 13 101 13 [1,3,12,9,11,8,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273614 : Forces 13 101 13 [1,3,0,9,11,8,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273615 : Forces 13 101 13 [1,3,0,9,11,8,6,10,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185430 : Forces 13 101 12 [1,3,0,9,11,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step273612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273614⟩, step273615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273616 : Forces 13 101 13 [1,3,0,9,0,8,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273617 : Forces 13 101 13 [1,3,12,9,0,8,6,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step273618 : Forces 13 101 13 [1,3,0,9,12,8,6,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273619 : Forces 13 101 13 [1,3,0,9,0,8,6,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185431 : Forces 13 101 12 [1,3,0,9,0,8,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273617⟩, True.intro⟩, step273618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273620 : Forces 13 101 13 [1,3,0,9,0,8,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273621 : Forces 13 101 13 [1,3,12,9,0,8,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step434625 : Forces 13 101 16 [1,3,0,9,12,8,6,10,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434626 : Forces 13 101 16 [1,3,15,9,12,8,6,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434627 : Forces 13 101 16 [1,3,0,9,12,8,6,10,15,11,2,5] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step409630 : Forces 13 101 15 [1,3,0,9,12,8,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step434625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360347 : Forces 13 101 14 [1,3,0,9,12,8,6,10,0,11,2,5] [] Required := by
  refine advance 5 7 ?_ step409630
  decide +kernel

theorem step273622 : Forces 13 101 13 [1,3,0,9,12,8,6,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360347
  decide +kernel

theorem step434628 : Forces 13 101 16 [1,3,0,9,0,8,6,10,12,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step434629 : Forces 13 101 16 [1,3,15,9,0,8,6,10,12,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434630 : Forces 13 101 16 [1,3,0,9,15,8,6,10,12,11,2,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step409631 : Forces 13 101 15 [1,3,0,9,0,8,6,10,12,11,2,5] [] Required := by
  refine splitGap ?_ step434628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434629⟩, True.intro⟩, step434630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360348 : Forces 13 101 14 [1,3,0,9,0,8,6,10,12,11,2,5] [] Required := by
  refine advance 5 7 ?_ step409631
  decide +kernel

theorem step273623 : Forces 13 101 13 [1,3,0,9,0,8,6,10,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360348
  decide +kernel

theorem step185432 : Forces 13 101 12 [1,3,0,9,0,8,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step273620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273621⟩, True.intro⟩, step273622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116356 : Forces 13 101 11 [1,3,0,9,0,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185429⟩, True.intro⟩, step185430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185431⟩, step185432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185433 : Forces 13 101 12 [1,3,0,9,0,8,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185434 : Forces 13 101 12 [1,3,11,9,0,8,6,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273624 : Forces 13 101 13 [1,3,0,9,11,8,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273625 : Forces 13 101 13 [1,3,12,9,11,8,6,0,10,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step273626 : Forces 13 101 13 [1,3,0,9,11,8,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273627 : Forces 13 101 13 [1,3,0,9,11,8,6,0,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185435 : Forces 13 101 12 [1,3,0,9,11,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273626⟩, True.intro⟩, step273627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273628 : Forces 13 101 13 [1,3,0,9,0,8,6,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273629 : Forces 13 101 13 [1,3,12,9,0,8,6,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step273630 : Forces 13 101 13 [1,3,0,9,12,8,6,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273631 : Forces 13 101 13 [1,3,0,9,0,8,6,11,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185436 : Forces 13 101 12 [1,3,0,9,0,8,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step273628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273629⟩, True.intro⟩, step273630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273632 : Forces 13 101 13 [1,3,0,9,0,8,6,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273633 : Forces 13 101 13 [1,3,12,9,0,8,6,0,10,11,2,5] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step273634 : Forces 13 101 13 [1,3,0,9,12,8,6,0,10,11,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step273635 : Forces 13 101 13 [1,3,0,9,0,8,6,12,10,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185437 : Forces 13 101 12 [1,3,0,9,0,8,6,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step273632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273633⟩, True.intro⟩, step273634⟩, True.intro⟩, True.intro⟩, step273635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116357 : Forces 13 101 11 [1,3,0,9,0,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185434⟩, True.intro⟩, step185435⟩, True.intro⟩, True.intro⟩, step185436⟩, True.intro⟩, step185437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185438 : Forces 13 101 12 [1,3,0,9,0,8,6,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step185439 : Forces 13 101 12 [1,3,11,9,0,8,6,0,0,10,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step360349 : Forces 13 101 14 [1,3,0,9,11,8,6,0,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step360350 : Forces 13 101 14 [1,3,13,9,11,8,6,0,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360351 : Forces 13 101 14 [1,3,0,9,11,8,6,13,0,10,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step360352 : Forces 13 101 14 [1,3,0,9,11,8,6,0,13,10,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step273636 : Forces 13 101 13 [1,3,0,9,11,8,6,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step360349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360351⟩, step360352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185440 : Forces 13 101 12 [1,3,0,9,11,8,6,0,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273636
  decide +kernel

theorem step185441 : Forces 13 101 12 [1,3,0,9,0,8,6,11,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step185442 : Forces 13 101 12 [1,3,0,9,0,8,6,0,11,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step116358 : Forces 13 101 11 [1,3,0,9,0,8,6,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step185438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185439⟩, True.intro⟩, step185440⟩, True.intro⟩, True.intro⟩, step185441⟩, step185442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62868 : Forces 13 101 10 [1,3,0,9,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116354⟩, True.intro⟩, step116355⟩, True.intro⟩, True.intro⟩, step116356⟩, step116357⟩, step116358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116359 : Forces 13 101 11 [1,3,0,0,9,8,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step116360 : Forces 13 101 11 [1,3,10,0,9,8,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185443 : Forces 13 101 12 [1,3,0,10,9,8,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185444 : Forces 13 101 12 [1,3,11,10,9,8,6,0,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step185445 : Forces 13 101 12 [1,3,0,10,9,8,6,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step273637 : Forces 13 101 13 [1,3,0,10,9,8,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273638 : Forces 13 101 13 [1,3,12,10,9,8,6,0,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step273639 : Forces 13 101 13 [1,3,0,10,9,8,6,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step273640 : Forces 13 101 13 [1,3,0,10,9,8,6,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185446 : Forces 13 101 12 [1,3,0,10,9,8,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273639⟩, True.intro⟩, step273640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273641 : Forces 13 101 13 [1,3,0,10,9,8,6,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step273642 : Forces 13 101 13 [1,3,12,10,9,8,6,0,0,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c928389418420a),(1,p 0x194c941c420c),(1,p 0x9a6420e)] ?_
  decide +kernel

theorem step273643 : Forces 13 101 13 [1,3,0,10,9,8,6,12,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step273644 : Forces 13 101 13 [1,3,0,10,9,8,6,0,12,11,2,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step185447 : Forces 13 101 12 [1,3,0,10,9,8,6,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step273641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273643⟩, step273644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116361 : Forces 13 101 11 [1,3,0,10,9,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185445⟩, step185446⟩, step185447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185448 : Forces 13 101 12 [1,3,0,0,9,8,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185449 : Forces 13 101 12 [1,3,11,0,9,8,6,10,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273645 : Forces 13 101 13 [1,3,0,11,9,8,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273646 : Forces 13 101 13 [1,3,12,11,9,8,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273647 : Forces 13 101 13 [1,3,0,11,9,8,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273648 : Forces 13 101 13 [1,3,0,11,9,8,6,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185450 : Forces 13 101 12 [1,3,0,11,9,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step273645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273647⟩, step273648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273649 : Forces 13 101 13 [1,3,0,0,9,8,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273650 : Forces 13 101 13 [1,3,12,0,9,8,6,10,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273651 : Forces 13 101 13 [1,3,0,12,9,8,6,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273652 : Forces 13 101 13 [1,3,0,0,9,8,6,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185451 : Forces 13 101 12 [1,3,0,0,9,8,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273650⟩, step273651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185452 : Forces 13 101 12 [1,3,0,0,9,8,6,10,0,11,2,5] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step116362 : Forces 13 101 11 [1,3,0,0,9,8,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185449⟩, step185450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185451⟩, step185452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185453 : Forces 13 101 12 [1,3,0,0,9,8,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185454 : Forces 13 101 12 [1,3,11,0,9,8,6,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273653 : Forces 13 101 13 [1,3,0,11,9,8,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273654 : Forces 13 101 13 [1,3,12,11,9,8,6,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step273655 : Forces 13 101 13 [1,3,0,11,9,8,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273656 : Forces 13 101 13 [1,3,0,11,9,8,6,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185455 : Forces 13 101 12 [1,3,0,11,9,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273655⟩, True.intro⟩, step273656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185456 : Forces 13 101 12 [1,3,0,0,9,8,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185457 : Forces 13 101 12 [1,3,0,0,9,8,6,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step116363 : Forces 13 101 11 [1,3,0,0,9,8,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185454⟩, step185455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185456⟩, True.intro⟩, step185457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116364 : Forces 13 101 11 [1,3,0,0,9,8,6,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62869 : Forces 13 101 10 [1,3,0,0,9,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116360⟩, step116361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116362⟩, step116363⟩, step116364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116365 : Forces 13 101 11 [1,3,0,0,0,8,6,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step116366 : Forces 13 101 11 [1,3,10,0,0,8,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185458 : Forces 13 101 12 [1,3,0,10,0,8,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185459 : Forces 13 101 12 [1,3,11,10,0,8,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273657 : Forces 13 101 13 [1,3,0,10,11,8,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273658 : Forces 13 101 13 [1,3,12,10,11,8,6,9,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273659 : Forces 13 101 13 [1,3,0,10,11,8,6,9,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273660 : Forces 13 101 13 [1,3,0,10,11,8,6,9,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185460 : Forces 13 101 12 [1,3,0,10,11,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273659⟩, step273660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273661 : Forces 13 101 13 [1,3,0,10,0,8,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273662 : Forces 13 101 13 [1,3,12,10,0,8,6,9,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step273663 : Forces 13 101 13 [1,3,0,10,12,8,6,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273664 : Forces 13 101 13 [1,3,0,10,0,8,6,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185461 : Forces 13 101 12 [1,3,0,10,0,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273662⟩, True.intro⟩, step273663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273665 : Forces 13 101 13 [1,3,0,10,0,8,6,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273666 : Forces 13 101 13 [1,3,12,10,0,8,6,9,0,11,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step445340 : Forces 13 101 17 [1,3,0,10,12,8,6,9,0,11,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445341 : Forces 13 101 17 [1,3,16,10,12,8,6,9,0,11,2,5] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step445342 : Forces 13 101 17 [1,3,0,10,12,8,6,9,16,11,2,5] [] Required := by
  refine collision 3 7 7 10 36 ?_
  decide +kernel

theorem step434631 : Forces 13 101 16 [1,3,0,10,12,8,6,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step445340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409632 : Forces 13 101 15 [1,3,0,10,12,8,6,9,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step434631
  decide +kernel

theorem step360353 : Forces 13 101 14 [1,3,0,10,12,8,6,9,0,11,2,5] [] Required := by
  refine advance 5 7 ?_ step409632
  decide +kernel

theorem step273667 : Forces 13 101 13 [1,3,0,10,12,8,6,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360353
  decide +kernel

theorem step273668 : Forces 13 101 13 [1,3,0,10,0,8,6,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step185462 : Forces 13 101 12 [1,3,0,10,0,8,6,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step273665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273666⟩, True.intro⟩, step273667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116367 : Forces 13 101 11 [1,3,0,10,0,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185459⟩, True.intro⟩, step185460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185461⟩, step185462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185463 : Forces 13 101 12 [1,3,0,0,10,8,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185464 : Forces 13 101 12 [1,3,11,0,10,8,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273669 : Forces 13 101 13 [1,3,0,11,10,8,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273670 : Forces 13 101 13 [1,3,12,11,10,8,6,9,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273671 : Forces 13 101 13 [1,3,0,11,10,8,6,9,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273672 : Forces 13 101 13 [1,3,0,11,10,8,6,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185465 : Forces 13 101 12 [1,3,0,11,10,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273671⟩, step273672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273673 : Forces 13 101 13 [1,3,0,0,10,8,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273674 : Forces 13 101 13 [1,3,12,0,10,8,6,9,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360354 : Forces 13 101 14 [1,3,0,12,10,8,6,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450906 : Forces 13 101 20 [1,3,13,12,10,8,6,9,11,0,2,5] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450907 : Forces 13 101 20 [1,3,13,12,10,8,6,9,11,19,2,5] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step450552 : Forces 13 101 19 [1,3,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step450906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449461 : Forces 13 101 18 [1,3,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine advance 4 6 ?_ step450552
  decide +kernel

theorem step445343 : Forces 13 101 17 [1,3,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine advance 0 3 ?_ step449461
  decide +kernel

theorem step434632 : Forces 13 101 16 [1,3,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine advance 1 3 ?_ step445343
  decide +kernel

theorem step409633 : Forces 13 101 15 [1,3,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine advance 6 8 ?_ step434632
  decide +kernel

theorem step360355 : Forces 13 101 14 [1,3,13,12,10,8,6,9,11,0,2,5] [] Required := by
  refine advance 5 7 ?_ step409633
  decide +kernel

theorem step360356 : Forces 13 101 14 [1,3,0,12,10,8,6,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273675 : Forces 13 101 13 [1,3,0,12,10,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step360354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273676 : Forces 13 101 13 [1,3,0,0,10,8,6,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185466 : Forces 13 101 12 [1,3,0,0,10,8,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273674⟩, step273675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185467 : Forces 13 101 12 [1,3,0,0,10,8,6,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116368 : Forces 13 101 11 [1,3,0,0,10,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185464⟩, step185465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185466⟩, step185467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185468 : Forces 13 101 12 [1,3,0,0,0,8,6,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185469 : Forces 13 101 12 [1,3,11,0,0,8,6,9,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273677 : Forces 13 101 13 [1,3,0,11,0,8,6,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273678 : Forces 13 101 13 [1,3,12,11,0,8,6,9,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273679 : Forces 13 101 13 [1,3,0,11,12,8,6,9,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step273680 : Forces 13 101 13 [1,3,0,11,0,8,6,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185470 : Forces 13 101 12 [1,3,0,11,0,8,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step273677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273678⟩, True.intro⟩, step273679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185471 : Forces 13 101 12 [1,3,0,0,11,8,6,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step185472 : Forces 13 101 12 [1,3,0,0,0,8,6,9,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step116369 : Forces 13 101 11 [1,3,0,0,0,8,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step185468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185469⟩, step185470⟩, step185471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116370 : Forces 13 101 11 [1,3,0,0,0,8,6,9,0,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x4a522c91c318818c2),(6667,p 0x2529162108)] ?_
  decide +kernel

theorem step62870 : Forces 13 101 10 [1,3,0,0,0,8,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116366⟩, step116367⟩, step116368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116369⟩, step116370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116371 : Forces 13 101 11 [1,3,0,0,0,8,6,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step116372 : Forces 13 101 11 [1,3,10,0,0,8,6,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step185473 : Forces 13 101 12 [1,3,0,10,0,8,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185474 : Forces 13 101 12 [1,3,11,10,0,8,6,0,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273681 : Forces 13 101 13 [1,3,0,10,11,8,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273682 : Forces 13 101 13 [1,3,12,10,11,8,6,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step273683 : Forces 13 101 13 [1,3,0,10,11,8,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273684 : Forces 13 101 13 [1,3,0,10,11,8,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185475 : Forces 13 101 12 [1,3,0,10,11,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273683⟩, True.intro⟩, step273684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273685 : Forces 13 101 13 [1,3,0,10,0,8,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273686 : Forces 13 101 13 [1,3,12,10,0,8,6,11,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step273687 : Forces 13 101 13 [1,3,0,10,12,8,6,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273688 : Forces 13 101 13 [1,3,0,10,0,8,6,11,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185476 : Forces 13 101 12 [1,3,0,10,0,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273686⟩, True.intro⟩, step273687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273689 : Forces 13 101 13 [1,3,0,10,0,8,6,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273690 : Forces 13 101 13 [1,3,12,10,0,8,6,0,9,11,2,5] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step273691 : Forces 13 101 13 [1,3,0,10,12,8,6,0,9,11,2,5] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step273692 : Forces 13 101 13 [1,3,0,10,0,8,6,12,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185477 : Forces 13 101 12 [1,3,0,10,0,8,6,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step273689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273690⟩, True.intro⟩, step273691⟩, True.intro⟩, True.intro⟩, step273692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116373 : Forces 13 101 11 [1,3,0,10,0,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185474⟩, True.intro⟩, step185475⟩, True.intro⟩, True.intro⟩, step185476⟩, True.intro⟩, step185477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185478 : Forces 13 101 12 [1,3,0,0,10,8,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185479 : Forces 13 101 12 [1,3,11,0,10,8,6,0,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273693 : Forces 13 101 13 [1,3,0,11,10,8,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step360357 : Forces 13 101 14 [1,3,12,11,10,8,6,0,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360358 : Forces 13 101 14 [1,3,12,11,10,8,6,13,9,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360359 : Forces 13 101 14 [1,3,12,11,10,8,6,0,9,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step273694 : Forces 13 101 13 [1,3,12,11,10,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step360357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360358⟩, True.intro⟩, step360359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273695 : Forces 13 101 13 [1,3,0,11,10,8,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step273696 : Forces 13 101 13 [1,3,0,11,10,8,6,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185480 : Forces 13 101 12 [1,3,0,11,10,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273695⟩, True.intro⟩, step273696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273697 : Forces 13 101 13 [1,3,0,0,10,8,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360360 : Forces 13 101 14 [1,3,12,0,10,8,6,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360361 : Forces 13 101 14 [1,3,12,13,10,8,6,11,9,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step360362 : Forces 13 101 14 [1,3,12,0,10,8,6,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273698 : Forces 13 101 13 [1,3,12,0,10,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step360360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360363 : Forces 13 101 14 [1,3,0,12,10,8,6,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360364 : Forces 13 101 14 [1,3,13,12,10,8,6,11,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360365 : Forces 13 101 14 [1,3,0,12,10,8,6,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273699 : Forces 13 101 13 [1,3,0,12,10,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step360363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273700 : Forces 13 101 13 [1,3,0,0,10,8,6,11,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step185481 : Forces 13 101 12 [1,3,0,0,10,8,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273698⟩, step273699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185482 : Forces 13 101 12 [1,3,0,0,10,8,6,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116374 : Forces 13 101 11 [1,3,0,0,10,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185479⟩, step185480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185481⟩, True.intro⟩, step185482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185483 : Forces 13 101 12 [1,3,0,0,0,8,6,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185484 : Forces 13 101 12 [1,3,11,0,0,8,6,10,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step273701 : Forces 13 101 13 [1,3,0,11,0,8,6,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273702 : Forces 13 101 13 [1,3,12,11,0,8,6,10,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360366 : Forces 13 101 14 [1,3,0,11,12,8,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360367 : Forces 13 101 14 [1,3,13,11,12,8,6,10,9,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360368 : Forces 13 101 14 [1,3,0,11,12,8,6,10,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273703 : Forces 13 101 13 [1,3,0,11,12,8,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273704 : Forces 13 101 13 [1,3,0,11,0,8,6,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185485 : Forces 13 101 12 [1,3,0,11,0,8,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step273701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273702⟩, True.intro⟩, step273703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185486 : Forces 13 101 12 [1,3,0,0,11,8,6,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step185487 : Forces 13 101 12 [1,3,0,0,0,8,6,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step116375 : Forces 13 101 11 [1,3,0,0,0,8,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step185483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185484⟩, step185485⟩, step185486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116376 : Forces 13 101 11 [1,3,0,0,0,8,6,0,9,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step62871 : Forces 13 101 10 [1,3,0,0,0,8,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116372⟩, step116373⟩, step116374⟩, True.intro⟩, True.intro⟩, step116375⟩, True.intro⟩, step116376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62872 : Forces 13 101 10 [1,3,0,0,0,8,6,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step29520 : Forces 13 101 9 [1,3,0,0,0,8,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62867⟩, step62868⟩, step62869⟩, True.intro⟩, True.intro⟩, step62870⟩, step62871⟩, step62872⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
