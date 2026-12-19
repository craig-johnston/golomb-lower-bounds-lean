import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23866 : Forces 13 101 9 [1,2,0,7,0,0,5,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23867 : Forces 13 101 9 [1,2,8,7,0,0,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53334 : Forces 13 101 10 [1,2,0,7,8,0,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53335 : Forces 13 101 10 [1,2,9,7,8,0,5,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step169775 : Forces 13 101 12 [1,2,0,7,8,9,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169776 : Forces 13 101 12 [1,2,11,7,8,9,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257480 : Forces 13 101 13 [1,2,0,7,8,9,5,11,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257481 : Forces 13 101 13 [1,2,12,7,8,9,5,11,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257482 : Forces 13 101 13 [1,2,0,7,8,9,5,11,12,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257483 : Forces 13 101 13 [1,2,0,7,8,9,5,11,0,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169777 : Forces 13 101 12 [1,2,0,7,8,9,5,11,0,0,6,4] [] Required := by
  refine splitGap ?_ step257480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257482⟩, step257483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257484 : Forces 13 101 13 [1,2,0,7,8,9,5,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257485 : Forces 13 101 13 [1,2,12,7,8,9,5,0,11,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257486 : Forces 13 101 13 [1,2,0,7,8,9,5,12,11,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step257487 : Forces 13 101 13 [1,2,0,7,8,9,5,0,11,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169778 : Forces 13 101 12 [1,2,0,7,8,9,5,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step257484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257486⟩, True.intro⟩, step257487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169779 : Forces 13 101 12 [1,2,0,7,8,9,5,0,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104361 : Forces 13 101 11 [1,2,0,7,8,9,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169777⟩, step169778⟩, step169779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53336 : Forces 13 101 10 [1,2,0,7,8,9,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104361
  decide +kernel

theorem step169780 : Forces 13 101 12 [1,2,0,7,8,0,5,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169781 : Forces 13 101 12 [1,2,11,7,8,0,5,9,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step257488 : Forces 13 101 13 [1,2,0,7,8,11,5,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257489 : Forces 13 101 13 [1,2,12,7,8,11,5,9,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257490 : Forces 13 101 13 [1,2,0,7,8,11,5,9,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step350631 : Forces 13 101 14 [1,2,0,7,8,11,5,9,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350632 : Forces 13 101 14 [1,2,13,7,8,11,5,9,0,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350633 : Forces 13 101 14 [1,2,0,7,8,11,5,9,13,12,6,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step257491 : Forces 13 101 13 [1,2,0,7,8,11,5,9,0,12,6,4] [] Required := by
  refine splitGap ?_ step350631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169782 : Forces 13 101 12 [1,2,0,7,8,11,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step257488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257490⟩, step257491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169783 : Forces 13 101 12 [1,2,0,7,8,0,5,9,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257492 : Forces 13 101 13 [1,2,0,7,8,0,5,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257493 : Forces 13 101 13 [1,2,12,7,8,0,5,9,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257494 : Forces 13 101 13 [1,2,0,7,8,12,5,9,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257495 : Forces 13 101 13 [1,2,0,7,8,0,5,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169784 : Forces 13 101 12 [1,2,0,7,8,0,5,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step257492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257493⟩, True.intro⟩, True.intro⟩, step257494⟩, True.intro⟩, True.intro⟩, step257495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104362 : Forces 13 101 11 [1,2,0,7,8,0,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169781⟩, True.intro⟩, True.intro⟩, step169782⟩, True.intro⟩, True.intro⟩, step169783⟩, step169784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53337 : Forces 13 101 10 [1,2,0,7,8,0,5,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104362
  decide +kernel

theorem step169785 : Forces 13 101 12 [1,2,0,7,8,0,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169786 : Forces 13 101 12 [1,2,11,7,8,0,5,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step257496 : Forces 13 101 13 [1,2,0,7,8,11,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257497 : Forces 13 101 13 [1,2,12,7,8,11,5,0,9,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step257498 : Forces 13 101 13 [1,2,0,7,8,11,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257499 : Forces 13 101 13 [1,2,0,7,8,11,5,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step169787 : Forces 13 101 12 [1,2,0,7,8,11,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step257496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257498⟩, True.intro⟩, step257499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169788 : Forces 13 101 12 [1,2,0,7,8,0,5,11,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257500 : Forces 13 101 13 [1,2,0,7,8,0,5,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257501 : Forces 13 101 13 [1,2,12,7,8,0,5,0,9,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257502 : Forces 13 101 13 [1,2,0,7,8,12,5,0,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257503 : Forces 13 101 13 [1,2,0,7,8,0,5,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169789 : Forces 13 101 12 [1,2,0,7,8,0,5,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step257500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257501⟩, True.intro⟩, True.intro⟩, step257502⟩, True.intro⟩, step257503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104363 : Forces 13 101 11 [1,2,0,7,8,0,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169786⟩, True.intro⟩, True.intro⟩, step169787⟩, True.intro⟩, step169788⟩, True.intro⟩, step169789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53338 : Forces 13 101 10 [1,2,0,7,8,0,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104363
  decide +kernel

theorem step53339 : Forces 13 101 10 [1,2,0,7,8,0,5,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step23868 : Forces 13 101 9 [1,2,0,7,8,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step53334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53335⟩, True.intro⟩, True.intro⟩, step53336⟩, True.intro⟩, step53337⟩, step53338⟩, step53339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53340 : Forces 13 101 10 [1,2,0,7,0,8,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53341 : Forces 13 101 10 [1,2,9,7,0,8,5,0,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step169790 : Forces 13 101 12 [1,2,0,7,9,8,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169791 : Forces 13 101 12 [1,2,11,7,9,8,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step169792 : Forces 13 101 12 [1,2,0,7,9,8,5,11,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step257504 : Forces 13 101 13 [1,2,0,7,9,8,5,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257505 : Forces 13 101 13 [1,2,12,7,9,8,5,0,11,0,6,4] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step257506 : Forces 13 101 13 [1,2,0,7,9,8,5,12,11,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step257507 : Forces 13 101 13 [1,2,0,7,9,8,5,0,11,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169793 : Forces 13 101 12 [1,2,0,7,9,8,5,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step257504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257506⟩, True.intro⟩, step257507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169794 : Forces 13 101 12 [1,2,0,7,9,8,5,0,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104364 : Forces 13 101 11 [1,2,0,7,9,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169792⟩, step169793⟩, step169794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53342 : Forces 13 101 10 [1,2,0,7,9,8,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104364
  decide +kernel

theorem step169795 : Forces 13 101 12 [1,2,0,7,0,8,5,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169796 : Forces 13 101 12 [1,2,11,7,0,8,5,9,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step257508 : Forces 13 101 13 [1,2,0,7,11,8,5,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257509 : Forces 13 101 13 [1,2,12,7,11,8,5,9,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257510 : Forces 13 101 13 [1,2,0,7,11,8,5,9,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257511 : Forces 13 101 13 [1,2,0,7,11,8,5,9,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169797 : Forces 13 101 12 [1,2,0,7,11,8,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step257508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257510⟩, step257511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257512 : Forces 13 101 13 [1,2,0,7,0,8,5,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257513 : Forces 13 101 13 [1,2,12,7,0,8,5,9,11,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257514 : Forces 13 101 13 [1,2,0,7,12,8,5,9,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step257515 : Forces 13 101 13 [1,2,0,7,0,8,5,9,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169798 : Forces 13 101 12 [1,2,0,7,0,8,5,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step257512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257513⟩, True.intro⟩, step257514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257516 : Forces 13 101 13 [1,2,0,7,0,8,5,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257517 : Forces 13 101 13 [1,2,12,7,0,8,5,9,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step432534 : Forces 13 101 16 [1,2,0,7,12,8,5,9,0,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432535 : Forces 13 101 16 [1,2,15,7,12,8,5,9,0,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432536 : Forces 13 101 16 [1,2,0,7,12,8,5,9,15,11,6,4] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step404673 : Forces 13 101 15 [1,2,0,7,12,8,5,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step432534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350634 : Forces 13 101 14 [1,2,0,7,12,8,5,9,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step404673
  decide +kernel

theorem step257518 : Forces 13 101 13 [1,2,0,7,12,8,5,9,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step350634
  decide +kernel

theorem step257519 : Forces 13 101 13 [1,2,0,7,0,8,5,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169799 : Forces 13 101 12 [1,2,0,7,0,8,5,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step257516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257517⟩, True.intro⟩, step257518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104365 : Forces 13 101 11 [1,2,0,7,0,8,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169796⟩, True.intro⟩, step169797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169798⟩, step169799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53343 : Forces 13 101 10 [1,2,0,7,0,8,5,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104365
  decide +kernel

theorem step169800 : Forces 13 101 12 [1,2,0,7,0,8,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169801 : Forces 13 101 12 [1,2,11,7,0,8,5,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257520 : Forces 13 101 13 [1,2,0,7,11,8,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257521 : Forces 13 101 13 [1,2,12,7,11,8,5,0,9,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step257522 : Forces 13 101 13 [1,2,0,7,11,8,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257523 : Forces 13 101 13 [1,2,0,7,11,8,5,0,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169802 : Forces 13 101 12 [1,2,0,7,11,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step257520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257522⟩, True.intro⟩, step257523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257524 : Forces 13 101 13 [1,2,0,7,0,8,5,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257525 : Forces 13 101 13 [1,2,12,7,0,8,5,11,9,0,6,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step257526 : Forces 13 101 13 [1,2,0,7,12,8,5,11,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step257527 : Forces 13 101 13 [1,2,0,7,0,8,5,11,9,12,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169803 : Forces 13 101 12 [1,2,0,7,0,8,5,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step257524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257525⟩, True.intro⟩, step257526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257528 : Forces 13 101 13 [1,2,0,7,0,8,5,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257529 : Forces 13 101 13 [1,2,12,7,0,8,5,0,9,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257530 : Forces 13 101 13 [1,2,0,7,12,8,5,0,9,11,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step257531 : Forces 13 101 13 [1,2,0,7,0,8,5,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169804 : Forces 13 101 12 [1,2,0,7,0,8,5,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step257528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257529⟩, True.intro⟩, step257530⟩, True.intro⟩, True.intro⟩, step257531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104366 : Forces 13 101 11 [1,2,0,7,0,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169801⟩, True.intro⟩, step169802⟩, True.intro⟩, True.intro⟩, step169803⟩, True.intro⟩, step169804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53344 : Forces 13 101 10 [1,2,0,7,0,8,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104366
  decide +kernel

theorem step169805 : Forces 13 101 12 [1,2,0,7,0,8,5,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169806 : Forces 13 101 12 [1,2,11,7,0,8,5,0,0,9,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step169807 : Forces 13 101 12 [1,2,0,7,11,8,5,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step257532 : Forces 13 101 13 [1,2,0,7,0,8,5,11,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257533 : Forces 13 101 13 [1,2,12,7,0,8,5,11,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step257534 : Forces 13 101 13 [1,2,0,7,12,8,5,11,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step404674 : Forces 13 101 15 [1,2,0,7,0,8,5,11,12,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step404675 : Forces 13 101 15 [1,2,14,7,0,8,5,11,12,9,6,4] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step404676 : Forces 13 101 15 [1,2,0,7,14,8,5,11,12,9,6,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step350635 : Forces 13 101 14 [1,2,0,7,0,8,5,11,12,9,6,4] [] Required := by
  refine splitGap ?_ step404674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404675⟩, True.intro⟩, step404676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257535 : Forces 13 101 13 [1,2,0,7,0,8,5,11,12,9,6,4] [] Required := by
  refine advance 5 7 ?_ step350635
  decide +kernel

theorem step169808 : Forces 13 101 12 [1,2,0,7,0,8,5,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step257532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257533⟩, True.intro⟩, step257534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257536 : Forces 13 101 13 [1,2,0,7,0,8,5,0,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257537 : Forces 13 101 13 [1,2,12,7,0,8,5,0,11,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step257538 : Forces 13 101 13 [1,2,0,7,12,8,5,0,11,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step404677 : Forces 13 101 15 [1,2,0,7,0,8,5,12,11,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step404678 : Forces 13 101 15 [1,2,14,7,0,8,5,12,11,9,6,4] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step444614 : Forces 13 101 17 [1,2,0,7,14,8,5,12,11,9,6,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444615 : Forces 13 101 17 [1,2,16,7,14,8,5,12,11,9,6,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step432537 : Forces 13 101 16 [1,2,0,7,14,8,5,12,11,9,6,4] [] Required := by
  refine splitGap ?_ step444614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404679 : Forces 13 101 15 [1,2,0,7,14,8,5,12,11,9,6,4] [] Required := by
  refine advance 9 11 ?_ step432537
  decide +kernel

theorem step350636 : Forces 13 101 14 [1,2,0,7,0,8,5,12,11,9,6,4] [] Required := by
  refine splitGap ?_ step404677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404678⟩, True.intro⟩, step404679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257539 : Forces 13 101 13 [1,2,0,7,0,8,5,12,11,9,6,4] [] Required := by
  refine advance 5 7 ?_ step350636
  decide +kernel

theorem step169809 : Forces 13 101 12 [1,2,0,7,0,8,5,0,11,9,6,4] [] Required := by
  refine splitGap ?_ step257536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257537⟩, True.intro⟩, step257538⟩, True.intro⟩, True.intro⟩, step257539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104367 : Forces 13 101 11 [1,2,0,7,0,8,5,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step169805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169806⟩, True.intro⟩, step169807⟩, True.intro⟩, True.intro⟩, step169808⟩, step169809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53345 : Forces 13 101 10 [1,2,0,7,0,8,5,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104367
  decide +kernel

theorem step23869 : Forces 13 101 9 [1,2,0,7,0,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step53340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53341⟩, True.intro⟩, step53342⟩, True.intro⟩, True.intro⟩, step53343⟩, step53344⟩, step53345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53346 : Forces 13 101 10 [1,2,0,7,0,0,5,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53347 : Forces 13 101 10 [1,2,9,7,0,0,5,8,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step169810 : Forces 13 101 12 [1,2,0,7,9,0,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169811 : Forces 13 101 12 [1,2,11,7,9,0,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step169812 : Forces 13 101 12 [1,2,0,7,9,11,5,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169813 : Forces 13 101 12 [1,2,0,7,9,0,5,8,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257540 : Forces 13 101 13 [1,2,0,7,9,0,5,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257541 : Forces 13 101 13 [1,2,12,7,9,0,5,8,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257542 : Forces 13 101 13 [1,2,0,7,9,12,5,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257543 : Forces 13 101 13 [1,2,0,7,9,0,5,8,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169814 : Forces 13 101 12 [1,2,0,7,9,0,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step257540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257541⟩, True.intro⟩, True.intro⟩, step257542⟩, True.intro⟩, True.intro⟩, step257543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104368 : Forces 13 101 11 [1,2,0,7,9,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169811⟩, True.intro⟩, True.intro⟩, step169812⟩, True.intro⟩, True.intro⟩, step169813⟩, step169814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53348 : Forces 13 101 10 [1,2,0,7,9,0,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104368
  decide +kernel

theorem step169815 : Forces 13 101 12 [1,2,0,7,0,9,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169816 : Forces 13 101 12 [1,2,11,7,0,9,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257544 : Forces 13 101 13 [1,2,0,7,11,9,5,8,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257545 : Forces 13 101 13 [1,2,12,7,11,9,5,8,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step257546 : Forces 13 101 13 [1,2,0,7,11,9,5,8,12,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step257547 : Forces 13 101 13 [1,2,0,7,11,9,5,8,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169817 : Forces 13 101 12 [1,2,0,7,11,9,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step257544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257546⟩, step257547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257548 : Forces 13 101 13 [1,2,0,7,0,9,5,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257549 : Forces 13 101 13 [1,2,12,7,0,9,5,8,11,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step257550 : Forces 13 101 13 [1,2,0,7,12,9,5,8,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step257551 : Forces 13 101 13 [1,2,0,7,0,9,5,8,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169818 : Forces 13 101 12 [1,2,0,7,0,9,5,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step257548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257549⟩, True.intro⟩, step257550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257552 : Forces 13 101 13 [1,2,0,7,0,9,5,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257553 : Forces 13 101 13 [1,2,12,7,0,9,5,8,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257554 : Forces 13 101 13 [1,2,0,7,12,9,5,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step432538 : Forces 13 101 16 [1,2,0,7,0,9,5,8,12,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432539 : Forces 13 101 16 [1,2,15,7,0,9,5,8,12,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432540 : Forces 13 101 16 [1,2,0,7,15,9,5,8,12,11,6,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step404680 : Forces 13 101 15 [1,2,0,7,0,9,5,8,12,11,6,4] [] Required := by
  refine splitGap ?_ step432538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432539⟩, True.intro⟩, step432540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350637 : Forces 13 101 14 [1,2,0,7,0,9,5,8,12,11,6,4] [] Required := by
  refine advance 5 7 ?_ step404680
  decide +kernel

theorem step257555 : Forces 13 101 13 [1,2,0,7,0,9,5,8,12,11,6,4] [] Required := by
  refine advance 6 8 ?_ step350637
  decide +kernel

theorem step169819 : Forces 13 101 12 [1,2,0,7,0,9,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step257552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257553⟩, True.intro⟩, step257554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104369 : Forces 13 101 11 [1,2,0,7,0,9,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169816⟩, True.intro⟩, step169817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169818⟩, step169819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53349 : Forces 13 101 10 [1,2,0,7,0,9,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104369
  decide +kernel

theorem step169820 : Forces 13 101 12 [1,2,0,7,0,0,5,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step169821 : Forces 13 101 12 [1,2,11,7,0,0,5,8,9,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step169822 : Forces 13 101 12 [1,2,0,7,11,0,5,8,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257556 : Forces 13 101 13 [1,2,0,7,0,11,5,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257557 : Forces 13 101 13 [1,2,12,7,0,11,5,8,9,0,6,4] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step404681 : Forces 13 101 15 [1,2,0,7,12,11,5,8,9,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404682 : Forces 13 101 15 [1,2,14,7,12,11,5,8,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step404683 : Forces 13 101 15 [1,2,0,7,12,11,5,8,9,14,6,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step350638 : Forces 13 101 14 [1,2,0,7,12,11,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step404681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257558 : Forces 13 101 13 [1,2,0,7,12,11,5,8,9,0,6,4] [] Required := by
  refine advance 6 8 ?_ step350638
  decide +kernel

theorem step257559 : Forces 13 101 13 [1,2,0,7,0,11,5,8,9,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step169823 : Forces 13 101 12 [1,2,0,7,0,11,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step257556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257557⟩, True.intro⟩, step257558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169824 : Forces 13 101 12 [1,2,0,7,0,0,5,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step104370 : Forces 13 101 11 [1,2,0,7,0,0,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step169820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169821⟩, True.intro⟩, step169822⟩, step169823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53350 : Forces 13 101 10 [1,2,0,7,0,0,5,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104370
  decide +kernel

theorem step169825 : Forces 13 101 12 [1,2,0,7,0,0,5,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step169826 : Forces 13 101 12 [1,2,11,7,0,0,5,8,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257560 : Forces 13 101 13 [1,2,0,7,11,0,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257561 : Forces 13 101 13 [1,2,12,7,11,0,5,8,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404684 : Forces 13 101 15 [1,2,0,7,11,12,5,8,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404685 : Forces 13 101 15 [1,2,14,7,11,12,5,8,0,9,6,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step404686 : Forces 13 101 15 [1,2,0,7,11,12,5,8,14,9,6,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step350639 : Forces 13 101 14 [1,2,0,7,11,12,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step404684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257562 : Forces 13 101 13 [1,2,0,7,11,12,5,8,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step350639
  decide +kernel

theorem step257563 : Forces 13 101 13 [1,2,0,7,11,0,5,8,12,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169827 : Forces 13 101 12 [1,2,0,7,11,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step257560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257561⟩, True.intro⟩, True.intro⟩, step257562⟩, True.intro⟩, True.intro⟩, step257563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257564 : Forces 13 101 13 [1,2,0,7,0,11,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257565 : Forces 13 101 13 [1,2,12,7,0,11,5,8,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step257566 : Forces 13 101 13 [1,2,0,7,12,11,5,8,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step257567 : Forces 13 101 13 [1,2,0,7,0,11,5,8,12,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step169828 : Forces 13 101 12 [1,2,0,7,0,11,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step257564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257565⟩, True.intro⟩, step257566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169829 : Forces 13 101 12 [1,2,0,7,0,0,5,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104371 : Forces 13 101 11 [1,2,0,7,0,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step169825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169826⟩, True.intro⟩, step169827⟩, step169828⟩, True.intro⟩, True.intro⟩, step169829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53351 : Forces 13 101 10 [1,2,0,7,0,0,5,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104371
  decide +kernel

theorem step23870 : Forces 13 101 9 [1,2,0,7,0,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step53346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53347⟩, True.intro⟩, step53348⟩, step53349⟩, True.intro⟩, True.intro⟩, step53350⟩, step53351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53352 : Forces 13 101 10 [1,2,0,7,0,0,5,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53353 : Forces 13 101 10 [1,2,9,7,0,0,5,0,8,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step169830 : Forces 13 101 12 [1,2,0,7,9,0,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169831 : Forces 13 101 12 [1,2,11,7,9,0,5,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step169832 : Forces 13 101 12 [1,2,0,7,9,11,5,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169833 : Forces 13 101 12 [1,2,0,7,9,0,5,11,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step257568 : Forces 13 101 13 [1,2,0,7,9,0,5,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257569 : Forces 13 101 13 [1,2,12,7,9,0,5,0,8,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257570 : Forces 13 101 13 [1,2,0,7,9,12,5,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257571 : Forces 13 101 13 [1,2,0,7,9,0,5,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step169834 : Forces 13 101 12 [1,2,0,7,9,0,5,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step257568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257569⟩, True.intro⟩, True.intro⟩, step257570⟩, True.intro⟩, step257571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104372 : Forces 13 101 11 [1,2,0,7,9,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169831⟩, True.intro⟩, True.intro⟩, step169832⟩, True.intro⟩, step169833⟩, True.intro⟩, step169834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53354 : Forces 13 101 10 [1,2,0,7,9,0,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104372
  decide +kernel

theorem step169835 : Forces 13 101 12 [1,2,0,7,0,9,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169836 : Forces 13 101 12 [1,2,11,7,0,9,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257572 : Forces 13 101 13 [1,2,0,7,11,9,5,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257573 : Forces 13 101 13 [1,2,12,7,11,9,5,0,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257574 : Forces 13 101 13 [1,2,0,7,11,9,5,12,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step257575 : Forces 13 101 13 [1,2,0,7,11,9,5,0,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169837 : Forces 13 101 12 [1,2,0,7,11,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step257572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257574⟩, True.intro⟩, step257575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257576 : Forces 13 101 13 [1,2,0,7,0,9,5,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257577 : Forces 13 101 13 [1,2,12,7,0,9,5,11,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step257578 : Forces 13 101 13 [1,2,0,7,12,9,5,11,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step257579 : Forces 13 101 13 [1,2,0,7,0,9,5,11,8,12,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169838 : Forces 13 101 12 [1,2,0,7,0,9,5,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step257576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257577⟩, True.intro⟩, step257578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257580 : Forces 13 101 13 [1,2,0,7,0,9,5,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257581 : Forces 13 101 13 [1,2,12,7,0,9,5,0,8,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step257582 : Forces 13 101 13 [1,2,0,7,12,9,5,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257583 : Forces 13 101 13 [1,2,0,7,0,9,5,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step169839 : Forces 13 101 12 [1,2,0,7,0,9,5,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step257580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257581⟩, True.intro⟩, step257582⟩, True.intro⟩, True.intro⟩, step257583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104373 : Forces 13 101 11 [1,2,0,7,0,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169836⟩, True.intro⟩, step169837⟩, True.intro⟩, True.intro⟩, step169838⟩, True.intro⟩, step169839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53355 : Forces 13 101 10 [1,2,0,7,0,9,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104373
  decide +kernel

theorem step169840 : Forces 13 101 12 [1,2,0,7,0,0,5,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step169841 : Forces 13 101 12 [1,2,11,7,0,0,5,9,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step169842 : Forces 13 101 12 [1,2,0,7,11,0,5,9,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257584 : Forces 13 101 13 [1,2,0,7,0,11,5,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257585 : Forces 13 101 13 [1,2,12,7,0,11,5,9,8,0,6,4] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step350640 : Forces 13 101 14 [1,2,0,7,12,11,5,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350641 : Forces 13 101 14 [1,2,13,7,12,11,5,9,8,0,6,4] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step350642 : Forces 13 101 14 [1,2,0,7,12,11,5,9,8,13,6,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step257586 : Forces 13 101 13 [1,2,0,7,12,11,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step350640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257587 : Forces 13 101 13 [1,2,0,7,0,11,5,9,8,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step169843 : Forces 13 101 12 [1,2,0,7,0,11,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step257584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257585⟩, True.intro⟩, step257586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169844 : Forces 13 101 12 [1,2,0,7,0,0,5,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step104374 : Forces 13 101 11 [1,2,0,7,0,0,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169841⟩, True.intro⟩, step169842⟩, step169843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53356 : Forces 13 101 10 [1,2,0,7,0,0,5,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104374
  decide +kernel

theorem step169845 : Forces 13 101 12 [1,2,0,7,0,0,5,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step169846 : Forces 13 101 12 [1,2,11,7,0,0,5,0,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x324a0e4d11ca40a51852882942),(1,p 0x4c941c89e3148),(1,p 0x4c841c79a2948)] ?_
  decide +kernel

theorem step257588 : Forces 13 101 13 [1,2,0,7,11,0,5,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257589 : Forces 13 101 13 [1,2,12,7,11,0,5,0,8,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step257590 : Forces 13 101 13 [1,2,0,7,11,12,5,0,8,9,6,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step257591 : Forces 13 101 13 [1,2,0,7,11,0,5,12,8,9,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step169847 : Forces 13 101 12 [1,2,0,7,11,0,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step257588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257589⟩, True.intro⟩, True.intro⟩, step257590⟩, True.intro⟩, step257591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257592 : Forces 13 101 13 [1,2,0,7,0,11,5,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257593 : Forces 13 101 13 [1,2,12,7,0,11,5,0,8,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step257594 : Forces 13 101 13 [1,2,0,7,12,11,5,0,8,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step257595 : Forces 13 101 13 [1,2,0,7,0,11,5,12,8,9,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step169848 : Forces 13 101 12 [1,2,0,7,0,11,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step257592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257593⟩, True.intro⟩, step257594⟩, True.intro⟩, True.intro⟩, step257595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169849 : Forces 13 101 12 [1,2,0,7,0,0,5,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104375 : Forces 13 101 11 [1,2,0,7,0,0,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169846⟩, True.intro⟩, step169847⟩, step169848⟩, True.intro⟩, step169849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53357 : Forces 13 101 10 [1,2,0,7,0,0,5,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104375
  decide +kernel

theorem step23871 : Forces 13 101 9 [1,2,0,7,0,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step53352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53353⟩, True.intro⟩, step53354⟩, step53355⟩, True.intro⟩, step53356⟩, True.intro⟩, step53357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53358 : Forces 13 101 10 [1,2,0,7,0,0,5,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53359 : Forces 13 101 10 [1,2,9,7,0,0,5,0,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step169850 : Forces 13 101 12 [1,2,0,7,9,0,5,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169851 : Forces 13 101 12 [1,2,11,7,9,0,5,0,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169852 : Forces 13 101 12 [1,2,0,7,9,11,5,0,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169853 : Forces 13 101 12 [1,2,0,7,9,0,5,11,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step257596 : Forces 13 101 13 [1,2,0,7,9,0,5,0,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257597 : Forces 13 101 13 [1,2,12,7,9,0,5,0,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350643 : Forces 13 101 14 [1,2,0,7,9,12,5,0,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350644 : Forces 13 101 14 [1,2,13,7,9,12,5,0,11,8,6,4] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step350645 : Forces 13 101 14 [1,2,0,7,9,12,5,13,11,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step257598 : Forces 13 101 13 [1,2,0,7,9,12,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step350643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257599 : Forces 13 101 13 [1,2,0,7,9,0,5,12,11,8,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169854 : Forces 13 101 12 [1,2,0,7,9,0,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step257596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257597⟩, True.intro⟩, True.intro⟩, step257598⟩, True.intro⟩, step257599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104376 : Forces 13 101 11 [1,2,0,7,9,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step169850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169851⟩, True.intro⟩, True.intro⟩, step169852⟩, True.intro⟩, step169853⟩, step169854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53360 : Forces 13 101 10 [1,2,0,7,9,0,5,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104376
  decide +kernel

theorem step53361 : Forces 13 101 10 [1,2,0,7,0,9,5,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step53362 : Forces 13 101 10 [1,2,0,7,0,0,5,9,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step169855 : Forces 13 101 12 [1,2,0,7,0,0,5,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step169856 : Forces 13 101 12 [1,2,11,7,0,0,5,0,9,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169857 : Forces 13 101 12 [1,2,0,7,11,0,5,0,9,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step257600 : Forces 13 101 13 [1,2,0,7,0,11,5,0,9,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257601 : Forces 13 101 13 [1,2,12,7,0,11,5,0,9,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step257602 : Forces 13 101 13 [1,2,0,7,12,11,5,0,9,8,6,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step257603 : Forces 13 101 13 [1,2,0,7,0,11,5,12,9,8,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step169858 : Forces 13 101 12 [1,2,0,7,0,11,5,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step257600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257601⟩, True.intro⟩, step257602⟩, True.intro⟩, True.intro⟩, step257603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169859 : Forces 13 101 12 [1,2,0,7,0,0,5,11,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104377 : Forces 13 101 11 [1,2,0,7,0,0,5,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step169855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169856⟩, True.intro⟩, step169857⟩, step169858⟩, True.intro⟩, step169859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53363 : Forces 13 101 10 [1,2,0,7,0,0,5,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104377
  decide +kernel

theorem step23872 : Forces 13 101 9 [1,2,0,7,0,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step53358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53359⟩, True.intro⟩, step53360⟩, step53361⟩, True.intro⟩, step53362⟩, step53363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10879 : Forces 13 101 8 [1,2,0,7,0,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23867⟩, True.intro⟩, step23868⟩, step23869⟩, True.intro⟩, step23870⟩, step23871⟩, step23872⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
