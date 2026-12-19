import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62873 : Forces 13 101 10 [1,3,0,0,0,0,6,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step62874 : Forces 13 101 10 [1,3,9,0,0,0,6,8,0,0,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x6494a46962108),(6667,p 0x94a46962108)] ?_
  decide +kernel

theorem step116377 : Forces 13 101 11 [1,3,0,9,0,0,6,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step116378 : Forces 13 101 11 [1,3,10,9,0,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185488 : Forces 13 101 12 [1,3,0,9,10,0,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185489 : Forces 13 101 12 [1,3,11,9,10,0,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273705 : Forces 13 101 13 [1,3,0,9,10,11,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273706 : Forces 13 101 13 [1,3,12,9,10,11,6,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step360369 : Forces 13 101 14 [1,3,0,9,10,11,6,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360370 : Forces 13 101 14 [1,3,13,9,10,11,6,8,12,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step360371 : Forces 13 101 14 [1,3,0,9,10,11,6,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273707 : Forces 13 101 13 [1,3,0,9,10,11,6,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step360369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273708 : Forces 13 101 13 [1,3,0,9,10,11,6,8,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185490 : Forces 13 101 12 [1,3,0,9,10,11,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273707⟩, step273708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185491 : Forces 13 101 12 [1,3,0,9,10,0,6,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273709 : Forces 13 101 13 [1,3,0,9,10,0,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step273710 : Forces 13 101 13 [1,3,12,9,10,0,6,8,0,11,2,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a05a4e4483143988),(2143,p 0x94a4398c)] ?_
  decide +kernel

theorem step273711 : Forces 13 101 13 [1,3,0,9,10,12,6,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step273712 : Forces 13 101 13 [1,3,0,9,10,0,6,8,12,11,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step185492 : Forces 13 101 12 [1,3,0,9,10,0,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273710⟩, True.intro⟩, True.intro⟩, step273711⟩, True.intro⟩, True.intro⟩, step273712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116379 : Forces 13 101 11 [1,3,0,9,10,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185489⟩, True.intro⟩, True.intro⟩, step185490⟩, True.intro⟩, True.intro⟩, step185491⟩, step185492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185493 : Forces 13 101 12 [1,3,0,9,0,10,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185494 : Forces 13 101 12 [1,3,11,9,0,10,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273713 : Forces 13 101 13 [1,3,0,9,11,10,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273714 : Forces 13 101 13 [1,3,12,9,11,10,6,8,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step273715 : Forces 13 101 13 [1,3,0,9,11,10,6,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273716 : Forces 13 101 13 [1,3,0,9,11,10,6,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185495 : Forces 13 101 12 [1,3,0,9,11,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273715⟩, step273716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273717 : Forces 13 101 13 [1,3,0,9,0,10,6,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273718 : Forces 13 101 13 [1,3,12,9,0,10,6,8,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360372 : Forces 13 101 14 [1,3,0,9,12,10,6,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360373 : Forces 13 101 14 [1,3,13,9,12,10,6,8,11,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360374 : Forces 13 101 14 [1,3,0,9,12,10,6,8,11,13,2,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step273719 : Forces 13 101 13 [1,3,0,9,12,10,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step360372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273720 : Forces 13 101 13 [1,3,0,9,0,10,6,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185496 : Forces 13 101 12 [1,3,0,9,0,10,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273718⟩, True.intro⟩, step273719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273721 : Forces 13 101 13 [1,3,0,9,0,10,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273722 : Forces 13 101 13 [1,3,12,9,0,10,6,8,0,11,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step434633 : Forces 13 101 16 [1,3,0,9,12,10,6,8,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434634 : Forces 13 101 16 [1,3,15,9,12,10,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434635 : Forces 13 101 16 [1,3,0,9,12,10,6,8,15,11,2,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step409634 : Forces 13 101 15 [1,3,0,9,12,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step434633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360375 : Forces 13 101 14 [1,3,0,9,12,10,6,8,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409634
  decide +kernel

theorem step273723 : Forces 13 101 13 [1,3,0,9,12,10,6,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360375
  decide +kernel

theorem step273724 : Forces 13 101 13 [1,3,0,9,0,10,6,8,12,11,2,5] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step185497 : Forces 13 101 12 [1,3,0,9,0,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273722⟩, True.intro⟩, step273723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116380 : Forces 13 101 11 [1,3,0,9,0,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185494⟩, True.intro⟩, step185495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185496⟩, step185497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185498 : Forces 13 101 12 [1,3,0,9,0,0,6,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185499 : Forces 13 101 12 [1,3,11,9,0,0,6,8,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step273725 : Forces 13 101 13 [1,3,0,9,11,0,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273726 : Forces 13 101 13 [1,3,12,9,11,0,6,8,10,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step273727 : Forces 13 101 13 [1,3,0,9,11,12,6,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273728 : Forces 13 101 13 [1,3,0,9,11,0,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185500 : Forces 13 101 12 [1,3,0,9,11,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273726⟩, True.intro⟩, True.intro⟩, step273727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273729 : Forces 13 101 13 [1,3,0,9,0,11,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273730 : Forces 13 101 13 [1,3,12,9,0,11,6,8,10,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step360376 : Forces 13 101 14 [1,3,0,9,12,11,6,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360377 : Forces 13 101 14 [1,3,13,9,12,11,6,8,10,0,2,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step360378 : Forces 13 101 14 [1,3,0,9,12,11,6,8,10,13,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step273731 : Forces 13 101 13 [1,3,0,9,12,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step360376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273732 : Forces 13 101 13 [1,3,0,9,0,11,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185501 : Forces 13 101 12 [1,3,0,9,0,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273730⟩, True.intro⟩, step273731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185502 : Forces 13 101 12 [1,3,0,9,0,0,6,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116381 : Forces 13 101 11 [1,3,0,9,0,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185499⟩, True.intro⟩, step185500⟩, step185501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185503 : Forces 13 101 12 [1,3,0,9,0,0,6,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step185504 : Forces 13 101 12 [1,3,11,9,0,0,6,8,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step360379 : Forces 13 101 14 [1,3,0,9,11,0,6,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360380 : Forces 13 101 14 [1,3,13,9,11,0,6,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434636 : Forces 13 101 16 [1,3,0,9,11,13,6,8,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434637 : Forces 13 101 16 [1,3,15,9,11,13,6,8,0,10,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step434638 : Forces 13 101 16 [1,3,0,9,11,13,6,8,15,10,2,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step409635 : Forces 13 101 15 [1,3,0,9,11,13,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step434636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360381 : Forces 13 101 14 [1,3,0,9,11,13,6,8,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step409635
  decide +kernel

theorem step360382 : Forces 13 101 14 [1,3,0,9,11,0,6,8,13,10,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step273733 : Forces 13 101 13 [1,3,0,9,11,0,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step360379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360380⟩, True.intro⟩, True.intro⟩, step360381⟩, True.intro⟩, True.intro⟩, step360382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185505 : Forces 13 101 12 [1,3,0,9,11,0,6,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273733
  decide +kernel

theorem step185506 : Forces 13 101 12 [1,3,0,9,0,11,6,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185507 : Forces 13 101 12 [1,3,0,9,0,0,6,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116382 : Forces 13 101 11 [1,3,0,9,0,0,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step185503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185504⟩, True.intro⟩, step185505⟩, step185506⟩, True.intro⟩, True.intro⟩, step185507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62875 : Forces 13 101 10 [1,3,0,9,0,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116378⟩, True.intro⟩, step116379⟩, step116380⟩, True.intro⟩, True.intro⟩, step116381⟩, step116382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116383 : Forces 13 101 11 [1,3,0,0,9,0,6,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step116384 : Forces 13 101 11 [1,3,10,0,9,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185508 : Forces 13 101 12 [1,3,0,10,9,0,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185509 : Forces 13 101 12 [1,3,11,10,9,0,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273734 : Forces 13 101 13 [1,3,0,10,9,11,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273735 : Forces 13 101 13 [1,3,12,10,9,11,6,8,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step273736 : Forces 13 101 13 [1,3,0,10,9,11,6,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273737 : Forces 13 101 13 [1,3,0,10,9,11,6,8,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185510 : Forces 13 101 12 [1,3,0,10,9,11,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273736⟩, step273737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185511 : Forces 13 101 12 [1,3,0,10,9,0,6,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273738 : Forces 13 101 13 [1,3,0,10,9,0,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step273739 : Forces 13 101 13 [1,3,12,10,9,0,6,8,0,11,2,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a05a4e4483143988),(2143,p 0x94a4398c)] ?_
  decide +kernel

theorem step273740 : Forces 13 101 13 [1,3,0,10,9,12,6,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step273741 : Forces 13 101 13 [1,3,0,10,9,0,6,8,12,11,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step185512 : Forces 13 101 12 [1,3,0,10,9,0,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273739⟩, True.intro⟩, True.intro⟩, step273740⟩, True.intro⟩, True.intro⟩, step273741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116385 : Forces 13 101 11 [1,3,0,10,9,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185509⟩, True.intro⟩, True.intro⟩, step185510⟩, True.intro⟩, True.intro⟩, step185511⟩, step185512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185513 : Forces 13 101 12 [1,3,0,0,9,10,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185514 : Forces 13 101 12 [1,3,11,0,9,10,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273742 : Forces 13 101 13 [1,3,0,11,9,10,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273743 : Forces 13 101 13 [1,3,12,11,9,10,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273744 : Forces 13 101 13 [1,3,0,11,9,10,6,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273745 : Forces 13 101 13 [1,3,0,11,9,10,6,8,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185515 : Forces 13 101 12 [1,3,0,11,9,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273744⟩, step273745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185516 : Forces 13 101 12 [1,3,0,0,9,10,6,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step273746 : Forces 13 101 13 [1,3,0,0,9,10,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step273747 : Forces 13 101 13 [1,3,12,0,9,10,6,8,0,11,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step434639 : Forces 13 101 16 [1,3,0,12,9,10,6,8,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434640 : Forces 13 101 16 [1,3,15,12,9,10,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434641 : Forces 13 101 16 [1,3,0,12,9,10,6,8,15,11,2,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step409636 : Forces 13 101 15 [1,3,0,12,9,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step434639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360383 : Forces 13 101 14 [1,3,0,12,9,10,6,8,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409636
  decide +kernel

theorem step273748 : Forces 13 101 13 [1,3,0,12,9,10,6,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360383
  decide +kernel

theorem step273749 : Forces 13 101 13 [1,3,0,0,9,10,6,8,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step185517 : Forces 13 101 12 [1,3,0,0,9,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273747⟩, step273748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116386 : Forces 13 101 11 [1,3,0,0,9,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185514⟩, step185515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185516⟩, step185517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185518 : Forces 13 101 12 [1,3,0,0,9,0,6,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185519 : Forces 13 101 12 [1,3,11,0,9,0,6,8,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273750 : Forces 13 101 13 [1,3,0,11,9,0,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step360384 : Forces 13 101 14 [1,3,12,11,9,0,6,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step360385 : Forces 13 101 14 [1,3,12,11,9,13,6,8,10,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step360386 : Forces 13 101 14 [1,3,12,11,9,0,6,8,10,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273751 : Forces 13 101 13 [1,3,12,11,9,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step360384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273752 : Forces 13 101 13 [1,3,0,11,9,12,6,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273753 : Forces 13 101 13 [1,3,0,11,9,0,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185520 : Forces 13 101 12 [1,3,0,11,9,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273751⟩, True.intro⟩, True.intro⟩, step273752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273754 : Forces 13 101 13 [1,3,0,0,9,11,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360387 : Forces 13 101 14 [1,3,12,0,9,11,6,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360388 : Forces 13 101 14 [1,3,12,13,9,11,6,8,10,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step360389 : Forces 13 101 14 [1,3,12,0,9,11,6,8,10,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273755 : Forces 13 101 13 [1,3,12,0,9,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step360387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360390 : Forces 13 101 14 [1,3,0,12,9,11,6,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360391 : Forces 13 101 14 [1,3,13,12,9,11,6,8,10,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step360392 : Forces 13 101 14 [1,3,0,12,9,11,6,8,10,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273756 : Forces 13 101 13 [1,3,0,12,9,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step360390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273757 : Forces 13 101 13 [1,3,0,0,9,11,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185521 : Forces 13 101 12 [1,3,0,0,9,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273755⟩, step273756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185522 : Forces 13 101 12 [1,3,0,0,9,0,6,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116387 : Forces 13 101 11 [1,3,0,0,9,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185519⟩, step185520⟩, True.intro⟩, step185521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185523 : Forces 13 101 12 [1,3,0,0,9,0,6,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step185524 : Forces 13 101 12 [1,3,11,0,9,0,6,8,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step360393 : Forces 13 101 14 [1,3,0,11,9,0,6,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360394 : Forces 13 101 14 [1,3,13,11,9,0,6,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434642 : Forces 13 101 16 [1,3,0,11,9,13,6,8,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434643 : Forces 13 101 16 [1,3,15,11,9,13,6,8,0,10,2,5] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step434644 : Forces 13 101 16 [1,3,0,11,9,13,6,8,15,10,2,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step409637 : Forces 13 101 15 [1,3,0,11,9,13,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step434642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360395 : Forces 13 101 14 [1,3,0,11,9,13,6,8,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step409637
  decide +kernel

theorem step360396 : Forces 13 101 14 [1,3,0,11,9,0,6,8,13,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step273758 : Forces 13 101 13 [1,3,0,11,9,0,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step360393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360394⟩, True.intro⟩, True.intro⟩, step360395⟩, True.intro⟩, True.intro⟩, step360396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185525 : Forces 13 101 12 [1,3,0,11,9,0,6,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273758
  decide +kernel

theorem step185526 : Forces 13 101 12 [1,3,0,0,9,11,6,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185527 : Forces 13 101 12 [1,3,0,0,9,0,6,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116388 : Forces 13 101 11 [1,3,0,0,9,0,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step185523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185524⟩, step185525⟩, True.intro⟩, step185526⟩, True.intro⟩, True.intro⟩, step185527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62876 : Forces 13 101 10 [1,3,0,0,9,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116384⟩, step116385⟩, True.intro⟩, step116386⟩, True.intro⟩, True.intro⟩, step116387⟩, step116388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116389 : Forces 13 101 11 [1,3,0,0,0,9,6,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step116390 : Forces 13 101 11 [1,3,10,0,0,9,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185528 : Forces 13 101 12 [1,3,0,10,0,9,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185529 : Forces 13 101 12 [1,3,11,10,0,9,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273759 : Forces 13 101 13 [1,3,0,10,11,9,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273760 : Forces 13 101 13 [1,3,12,10,11,9,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273761 : Forces 13 101 13 [1,3,0,10,11,9,6,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273762 : Forces 13 101 13 [1,3,0,10,11,9,6,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185530 : Forces 13 101 12 [1,3,0,10,11,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273761⟩, step273762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273763 : Forces 13 101 13 [1,3,0,10,0,9,6,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273764 : Forces 13 101 13 [1,3,12,10,0,9,6,8,11,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360397 : Forces 13 101 14 [1,3,0,10,12,9,6,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360398 : Forces 13 101 14 [1,3,13,10,12,9,6,8,11,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step360399 : Forces 13 101 14 [1,3,0,10,12,9,6,8,11,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step273765 : Forces 13 101 13 [1,3,0,10,12,9,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step360397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273766 : Forces 13 101 13 [1,3,0,10,0,9,6,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185531 : Forces 13 101 12 [1,3,0,10,0,9,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273764⟩, True.intro⟩, step273765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273767 : Forces 13 101 13 [1,3,0,10,0,9,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273768 : Forces 13 101 13 [1,3,12,10,0,9,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step445344 : Forces 13 101 17 [1,3,0,10,12,9,6,8,0,11,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449462 : Forces 13 101 18 [1,3,16,10,12,9,6,8,0,11,2,5] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449463 : Forces 13 101 18 [1,3,16,10,12,9,6,8,17,11,2,5] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step445345 : Forces 13 101 17 [1,3,16,10,12,9,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step449462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445346 : Forces 13 101 17 [1,3,0,10,12,9,6,8,16,11,2,5] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step434645 : Forces 13 101 16 [1,3,0,10,12,9,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step445344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409638 : Forces 13 101 15 [1,3,0,10,12,9,6,8,0,11,2,5] [] Required := by
  refine advance 5 7 ?_ step434645
  decide +kernel

theorem step360400 : Forces 13 101 14 [1,3,0,10,12,9,6,8,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409638
  decide +kernel

theorem step273769 : Forces 13 101 13 [1,3,0,10,12,9,6,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360400
  decide +kernel

theorem step273770 : Forces 13 101 13 [1,3,0,10,0,9,6,8,12,11,2,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step185532 : Forces 13 101 12 [1,3,0,10,0,9,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273768⟩, True.intro⟩, step273769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116391 : Forces 13 101 11 [1,3,0,10,0,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185529⟩, True.intro⟩, step185530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185531⟩, step185532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185533 : Forces 13 101 12 [1,3,0,0,10,9,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185534 : Forces 13 101 12 [1,3,11,0,10,9,6,8,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273771 : Forces 13 101 13 [1,3,0,11,10,9,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273772 : Forces 13 101 13 [1,3,12,11,10,9,6,8,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step360401 : Forces 13 101 14 [1,3,0,11,10,9,6,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450553 : Forces 13 101 19 [1,3,13,11,10,9,6,8,12,0,2,5] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450554 : Forces 13 101 19 [1,3,13,11,10,9,6,8,12,18,2,5] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step449464 : Forces 13 101 18 [1,3,13,11,10,9,6,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step450553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445347 : Forces 13 101 17 [1,3,13,11,10,9,6,8,12,0,2,5] [] Required := by
  refine advance 0 3 ?_ step449464
  decide +kernel

theorem step434646 : Forces 13 101 16 [1,3,13,11,10,9,6,8,12,0,2,5] [] Required := by
  refine advance 1 3 ?_ step445347
  decide +kernel

theorem step409639 : Forces 13 101 15 [1,3,13,11,10,9,6,8,12,0,2,5] [] Required := by
  refine advance 5 7 ?_ step434646
  decide +kernel

theorem step360402 : Forces 13 101 14 [1,3,13,11,10,9,6,8,12,0,2,5] [] Required := by
  refine advance 6 8 ?_ step409639
  decide +kernel

theorem step360403 : Forces 13 101 14 [1,3,0,11,10,9,6,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273773 : Forces 13 101 13 [1,3,0,11,10,9,6,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step360401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273774 : Forces 13 101 13 [1,3,0,11,10,9,6,8,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185535 : Forces 13 101 12 [1,3,0,11,10,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273773⟩, step273774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185536 : Forces 13 101 12 [1,3,0,0,10,9,6,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step273775 : Forces 13 101 13 [1,3,0,0,10,9,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step273776 : Forces 13 101 13 [1,3,12,0,10,9,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step445348 : Forces 13 101 17 [1,3,0,12,10,9,6,8,0,11,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445349 : Forces 13 101 17 [1,3,16,12,10,9,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step445350 : Forces 13 101 17 [1,3,0,12,10,9,6,8,16,11,2,5] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step434647 : Forces 13 101 16 [1,3,0,12,10,9,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step445348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409640 : Forces 13 101 15 [1,3,0,12,10,9,6,8,0,11,2,5] [] Required := by
  refine advance 5 7 ?_ step434647
  decide +kernel

theorem step360404 : Forces 13 101 14 [1,3,0,12,10,9,6,8,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409640
  decide +kernel

theorem step273777 : Forces 13 101 13 [1,3,0,12,10,9,6,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360404
  decide +kernel

theorem step273778 : Forces 13 101 13 [1,3,0,0,10,9,6,8,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step185537 : Forces 13 101 12 [1,3,0,0,10,9,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273776⟩, step273777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116392 : Forces 13 101 11 [1,3,0,0,10,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185534⟩, step185535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185536⟩, step185537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185538 : Forces 13 101 12 [1,3,0,0,0,9,6,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185539 : Forces 13 101 12 [1,3,11,0,0,9,6,8,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273779 : Forces 13 101 13 [1,3,0,11,0,9,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273780 : Forces 13 101 13 [1,3,12,11,0,9,6,8,10,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step273781 : Forces 13 101 13 [1,3,0,11,12,9,6,8,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step273782 : Forces 13 101 13 [1,3,0,11,0,9,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185540 : Forces 13 101 12 [1,3,0,11,0,9,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273780⟩, True.intro⟩, step273781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273783 : Forces 13 101 13 [1,3,0,0,11,9,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273784 : Forces 13 101 13 [1,3,12,0,11,9,6,8,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273785 : Forces 13 101 13 [1,3,0,12,11,9,6,8,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step273786 : Forces 13 101 13 [1,3,0,0,11,9,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185541 : Forces 13 101 12 [1,3,0,0,11,9,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273784⟩, step273785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185542 : Forces 13 101 12 [1,3,0,0,0,9,6,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116393 : Forces 13 101 11 [1,3,0,0,0,9,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185539⟩, step185540⟩, step185541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116394 : Forces 13 101 11 [1,3,0,0,0,9,6,8,0,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x4a522c91c318818c2),(6667,p 0x2529162108)] ?_
  decide +kernel

theorem step62877 : Forces 13 101 10 [1,3,0,0,0,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116390⟩, step116391⟩, step116392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116393⟩, step116394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116395 : Forces 13 101 11 [1,3,0,0,0,0,6,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step116396 : Forces 13 101 11 [1,3,10,0,0,0,6,8,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185543 : Forces 13 101 12 [1,3,0,10,0,0,6,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185544 : Forces 13 101 12 [1,3,11,10,0,0,6,8,9,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273787 : Forces 13 101 13 [1,3,0,10,11,0,6,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step360405 : Forces 13 101 14 [1,3,12,10,11,0,6,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step360406 : Forces 13 101 14 [1,3,12,10,11,13,6,8,9,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360407 : Forces 13 101 14 [1,3,12,10,11,0,6,8,9,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step273788 : Forces 13 101 13 [1,3,12,10,11,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step360405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273789 : Forces 13 101 13 [1,3,0,10,11,12,6,8,9,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step273790 : Forces 13 101 13 [1,3,0,10,11,0,6,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185545 : Forces 13 101 12 [1,3,0,10,11,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273788⟩, True.intro⟩, True.intro⟩, step273789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185546 : Forces 13 101 12 [1,3,0,10,0,11,6,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185547 : Forces 13 101 12 [1,3,0,10,0,0,6,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116397 : Forces 13 101 11 [1,3,0,10,0,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185544⟩, True.intro⟩, step185545⟩, step185546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185548 : Forces 13 101 12 [1,3,0,0,10,0,6,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185549 : Forces 13 101 12 [1,3,11,0,10,0,6,8,9,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273791 : Forces 13 101 13 [1,3,0,11,10,0,6,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273792 : Forces 13 101 13 [1,3,12,11,10,0,6,8,9,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step360408 : Forces 13 101 14 [1,3,0,11,10,12,6,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360409 : Forces 13 101 14 [1,3,13,11,10,12,6,8,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360410 : Forces 13 101 14 [1,3,0,11,10,12,6,8,9,13,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step273793 : Forces 13 101 13 [1,3,0,11,10,12,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step360408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273794 : Forces 13 101 13 [1,3,0,11,10,0,6,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185550 : Forces 13 101 12 [1,3,0,11,10,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273792⟩, True.intro⟩, True.intro⟩, step273793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185551 : Forces 13 101 12 [1,3,0,0,10,11,6,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185552 : Forces 13 101 12 [1,3,0,0,10,0,6,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116398 : Forces 13 101 11 [1,3,0,0,10,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185549⟩, step185550⟩, True.intro⟩, step185551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185553 : Forces 13 101 12 [1,3,0,0,0,10,6,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185554 : Forces 13 101 12 [1,3,11,0,0,10,6,8,9,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step273795 : Forces 13 101 13 [1,3,0,11,0,10,6,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273796 : Forces 13 101 13 [1,3,12,11,0,10,6,8,9,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step273797 : Forces 13 101 13 [1,3,0,11,12,10,6,8,9,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step273798 : Forces 13 101 13 [1,3,0,11,0,10,6,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185555 : Forces 13 101 12 [1,3,0,11,0,10,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273796⟩, True.intro⟩, step273797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273799 : Forces 13 101 13 [1,3,0,0,11,10,6,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273800 : Forces 13 101 13 [1,3,12,0,11,10,6,8,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273801 : Forces 13 101 13 [1,3,0,12,11,10,6,8,9,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step273802 : Forces 13 101 13 [1,3,0,0,11,10,6,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185556 : Forces 13 101 12 [1,3,0,0,11,10,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273800⟩, step273801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185557 : Forces 13 101 12 [1,3,0,0,0,10,6,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step116399 : Forces 13 101 11 [1,3,0,0,0,10,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185554⟩, step185555⟩, step185556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116400 : Forces 13 101 11 [1,3,0,0,0,0,6,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62878 : Forces 13 101 10 [1,3,0,0,0,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step116395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116396⟩, step116397⟩, step116398⟩, step116399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62879 : Forces 13 101 10 [1,3,0,0,0,0,6,8,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step29521 : Forces 13 101 9 [1,3,0,0,0,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step62873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62874⟩, step62875⟩, step62876⟩, step62877⟩, True.intro⟩, True.intro⟩, step62878⟩, step62879⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
