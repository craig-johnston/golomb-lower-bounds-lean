import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56360 : Forces 13 101 10 [1,5,0,2,0,0,8,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56361 : Forces 13 101 10 [1,5,9,2,0,0,8,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step108319 : Forces 13 101 11 [1,5,0,2,9,0,8,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108320 : Forces 13 101 11 [1,5,10,2,9,0,8,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108321 : Forces 13 101 11 [1,5,0,2,9,10,8,0,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step262871 : Forces 13 101 13 [1,5,0,2,9,0,8,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step262872 : Forces 13 101 13 [1,5,12,2,9,0,8,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step353306 : Forces 13 101 14 [1,5,0,2,9,12,8,10,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step353307 : Forces 13 101 14 [1,5,13,2,9,12,8,10,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step353308 : Forces 13 101 14 [1,5,0,2,9,12,8,10,13,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353309 : Forces 13 101 14 [1,5,0,2,9,12,8,10,0,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step262873 : Forces 13 101 13 [1,5,0,2,9,12,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step353306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353308⟩, step353309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353310 : Forces 13 101 14 [1,5,0,2,9,0,8,10,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353311 : Forces 13 101 14 [1,5,13,2,9,0,8,10,12,0,4,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step353312 : Forces 13 101 14 [1,5,0,2,9,13,8,10,12,0,4,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step405987 : Forces 13 101 15 [1,5,0,2,9,0,8,10,12,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405988 : Forces 13 101 15 [1,5,14,2,9,0,8,10,12,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step405989 : Forces 13 101 15 [1,5,0,2,9,14,8,10,12,13,4,3] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step353313 : Forces 13 101 14 [1,5,0,2,9,0,8,10,12,13,4,3] [] Required := by
  refine splitGap ?_ step405987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405988⟩, True.intro⟩, True.intro⟩, step405989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262874 : Forces 13 101 13 [1,5,0,2,9,0,8,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step353310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353311⟩, True.intro⟩, True.intro⟩, step353312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353314 : Forces 13 101 14 [1,5,0,2,9,0,8,10,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353315 : Forces 13 101 14 [1,5,13,2,9,0,8,10,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step405990 : Forces 13 101 15 [1,5,0,2,9,13,8,10,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405991 : Forces 13 101 15 [1,5,14,2,9,13,8,10,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step405992 : Forces 13 101 15 [1,5,0,2,9,13,8,10,14,12,4,3] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step353316 : Forces 13 101 14 [1,5,0,2,9,13,8,10,0,12,4,3] [] Required := by
  refine splitGap ?_ step405990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405993 : Forces 13 101 15 [1,5,0,2,9,0,8,10,13,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405994 : Forces 13 101 15 [1,5,14,2,9,0,8,10,13,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step405995 : Forces 13 101 15 [1,5,0,2,9,14,8,10,13,12,4,3] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step353317 : Forces 13 101 14 [1,5,0,2,9,0,8,10,13,12,4,3] [] Required := by
  refine splitGap ?_ step405993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405994⟩, True.intro⟩, True.intro⟩, step405995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262875 : Forces 13 101 13 [1,5,0,2,9,0,8,10,0,12,4,3] [] Required := by
  refine splitGap ?_ step353314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353315⟩, True.intro⟩, True.intro⟩, step353316⟩, True.intro⟩, True.intro⟩, step353317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174784 : Forces 13 101 12 [1,5,0,2,9,0,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step262871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262872⟩, True.intro⟩, True.intro⟩, step262873⟩, True.intro⟩, True.intro⟩, step262874⟩, step262875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108322 : Forces 13 101 11 [1,5,0,2,9,0,8,10,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step174784
  decide +kernel

theorem step108323 : Forces 13 101 11 [1,5,0,2,9,0,8,0,10,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731439882c518828c2),(2,p 0x14a508420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step108324 : Forces 13 101 11 [1,5,0,2,9,0,8,0,0,10,4,3] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step56362 : Forces 13 101 10 [1,5,0,2,9,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step108319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108320⟩, True.intro⟩, True.intro⟩, step108321⟩, True.intro⟩, step108322⟩, step108323⟩, step108324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108325 : Forces 13 101 11 [1,5,0,2,0,9,8,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108326 : Forces 13 101 11 [1,5,10,2,0,9,8,0,0,0,4,3] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step174785 : Forces 13 101 12 [1,5,0,2,10,9,8,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step174786 : Forces 13 101 12 [1,5,11,2,10,9,8,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step174787 : Forces 13 101 12 [1,5,0,2,10,9,8,11,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step353318 : Forces 13 101 14 [1,5,0,2,10,9,8,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353319 : Forces 13 101 14 [1,5,13,2,10,9,8,0,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step353320 : Forces 13 101 14 [1,5,0,2,10,9,8,13,11,0,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step353321 : Forces 13 101 14 [1,5,0,2,10,9,8,0,11,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step262876 : Forces 13 101 13 [1,5,0,2,10,9,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step353318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353320⟩, True.intro⟩, step353321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174788 : Forces 13 101 12 [1,5,0,2,10,9,8,0,11,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262876
  decide +kernel

theorem step353322 : Forces 13 101 14 [1,5,0,2,10,9,8,0,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step353323 : Forces 13 101 14 [1,5,13,2,10,9,8,0,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353324 : Forces 13 101 14 [1,5,0,2,10,9,8,13,0,11,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step353325 : Forces 13 101 14 [1,5,0,2,10,9,8,0,13,11,4,3] [] Required := by
  refine priced 7 [(1,p 0x4c941c420c2c418820c2)] ?_
  decide +kernel

theorem step262877 : Forces 13 101 13 [1,5,0,2,10,9,8,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step353322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353324⟩, step353325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174789 : Forces 13 101 12 [1,5,0,2,10,9,8,0,0,11,4,3] [] Required := by
  refine advance 3 5 ?_ step262877
  decide +kernel

theorem step108327 : Forces 13 101 11 [1,5,0,2,10,9,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step174785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174787⟩, step174788⟩, step174789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174790 : Forces 13 101 12 [1,5,0,2,0,9,8,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174791 : Forces 13 101 12 [1,5,11,2,0,9,8,10,0,0,4,3] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262878 : Forces 13 101 13 [1,5,0,2,11,9,8,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262879 : Forces 13 101 13 [1,5,12,2,11,9,8,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step262880 : Forces 13 101 13 [1,5,0,2,11,9,8,10,12,0,4,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step405996 : Forces 13 101 15 [1,5,0,2,11,9,8,10,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405997 : Forces 13 101 15 [1,5,14,2,11,9,8,10,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step405998 : Forces 13 101 15 [1,5,0,2,11,9,8,10,14,12,4,3] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step353326 : Forces 13 101 14 [1,5,0,2,11,9,8,10,0,12,4,3] [] Required := by
  refine splitGap ?_ step405996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262881 : Forces 13 101 13 [1,5,0,2,11,9,8,10,0,12,4,3] [] Required := by
  refine advance 3 5 ?_ step353326
  decide +kernel

theorem step174792 : Forces 13 101 12 [1,5,0,2,11,9,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step262878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262880⟩, step262881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262882 : Forces 13 101 13 [1,5,0,2,0,9,8,10,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262883 : Forces 13 101 13 [1,5,12,2,0,9,8,10,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step262884 : Forces 13 101 13 [1,5,0,2,12,9,8,10,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262885 : Forces 13 101 13 [1,5,0,2,0,9,8,10,11,12,4,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step174793 : Forces 13 101 12 [1,5,0,2,0,9,8,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step262882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262883⟩, True.intro⟩, step262884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174794 : Forces 13 101 12 [1,5,0,2,0,9,8,10,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108328 : Forces 13 101 11 [1,5,0,2,0,9,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step174790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174791⟩, True.intro⟩, step174792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174793⟩, step174794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174795 : Forces 13 101 12 [1,5,0,2,0,9,8,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174796 : Forces 13 101 12 [1,5,11,2,0,9,8,0,10,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step262886 : Forces 13 101 13 [1,5,0,2,11,9,8,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262887 : Forces 13 101 13 [1,5,12,2,11,9,8,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step262888 : Forces 13 101 13 [1,5,0,2,11,9,8,12,10,0,4,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step262889 : Forces 13 101 13 [1,5,0,2,11,9,8,0,10,12,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step174797 : Forces 13 101 12 [1,5,0,2,11,9,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step262886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262888⟩, True.intro⟩, step262889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262890 : Forces 13 101 13 [1,5,0,2,0,9,8,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262891 : Forces 13 101 13 [1,5,12,2,0,9,8,11,10,0,4,3] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step262892 : Forces 13 101 13 [1,5,0,2,12,9,8,11,10,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262893 : Forces 13 101 13 [1,5,0,2,0,9,8,11,10,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174798 : Forces 13 101 12 [1,5,0,2,0,9,8,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step262890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262891⟩, True.intro⟩, step262892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262894 : Forces 13 101 13 [1,5,0,2,0,9,8,0,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262895 : Forces 13 101 13 [1,5,12,2,0,9,8,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262896 : Forces 13 101 13 [1,5,0,2,12,9,8,0,10,11,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step353327 : Forces 13 101 14 [1,5,0,2,0,9,8,12,10,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353328 : Forces 13 101 14 [1,5,13,2,0,9,8,12,10,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353329 : Forces 13 101 14 [1,5,0,2,13,9,8,12,10,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step262897 : Forces 13 101 13 [1,5,0,2,0,9,8,12,10,11,4,3] [] Required := by
  refine splitGap ?_ step353327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353328⟩, True.intro⟩, step353329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174799 : Forces 13 101 12 [1,5,0,2,0,9,8,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step262894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262895⟩, True.intro⟩, step262896⟩, True.intro⟩, True.intro⟩, step262897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108329 : Forces 13 101 11 [1,5,0,2,0,9,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step174795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174796⟩, True.intro⟩, step174797⟩, True.intro⟩, True.intro⟩, step174798⟩, True.intro⟩, step174799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108330 : Forces 13 101 11 [1,5,0,2,0,9,8,0,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step56363 : Forces 13 101 10 [1,5,0,2,0,9,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step108325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108326⟩, True.intro⟩, step108327⟩, True.intro⟩, True.intro⟩, step108328⟩, step108329⟩, step108330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108331 : Forces 13 101 11 [1,5,0,2,0,0,8,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108332 : Forces 13 101 11 [1,5,10,2,0,0,8,9,0,0,4,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step174800 : Forces 13 101 12 [1,5,0,2,10,0,8,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174801 : Forces 13 101 12 [1,5,11,2,10,0,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step353330 : Forces 13 101 14 [1,5,0,2,10,11,8,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step353331 : Forces 13 101 14 [1,5,13,2,10,11,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step405999 : Forces 13 101 15 [1,5,0,2,10,11,8,9,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406000 : Forces 13 101 15 [1,5,14,2,10,11,8,9,13,0,4,3] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step406001 : Forces 13 101 15 [1,5,0,2,10,11,8,9,13,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step353332 : Forces 13 101 14 [1,5,0,2,10,11,8,9,13,0,4,3] [] Required := by
  refine splitGap ?_ step405999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353333 : Forces 13 101 14 [1,5,0,2,10,11,8,9,0,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step262898 : Forces 13 101 13 [1,5,0,2,10,11,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step353330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353332⟩, step353333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174802 : Forces 13 101 12 [1,5,0,2,10,11,8,9,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262898
  decide +kernel

theorem step353334 : Forces 13 101 14 [1,5,0,2,10,0,8,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353335 : Forces 13 101 14 [1,5,13,2,10,0,8,9,11,0,4,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step406002 : Forces 13 101 15 [1,5,0,2,10,13,8,9,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406003 : Forces 13 101 15 [1,5,14,2,10,13,8,9,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406004 : Forces 13 101 15 [1,5,0,2,10,13,8,9,11,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353336 : Forces 13 101 14 [1,5,0,2,10,13,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step406002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353337 : Forces 13 101 14 [1,5,0,2,10,0,8,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262899 : Forces 13 101 13 [1,5,0,2,10,0,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step353334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353335⟩, True.intro⟩, True.intro⟩, step353336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174803 : Forces 13 101 12 [1,5,0,2,10,0,8,9,11,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262899
  decide +kernel

theorem step353338 : Forces 13 101 14 [1,5,0,2,10,0,8,9,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353339 : Forces 13 101 14 [1,5,13,2,10,0,8,9,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step406005 : Forces 13 101 15 [1,5,0,2,10,13,8,9,0,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406006 : Forces 13 101 15 [1,5,14,2,10,13,8,9,0,11,4,3] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step406007 : Forces 13 101 15 [1,5,0,2,10,13,8,9,14,11,4,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step353340 : Forces 13 101 14 [1,5,0,2,10,13,8,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step406005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406008 : Forces 13 101 15 [1,5,0,2,10,0,8,9,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406009 : Forces 13 101 15 [1,5,14,2,10,0,8,9,13,11,4,3] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step406010 : Forces 13 101 15 [1,5,0,2,10,14,8,9,13,11,4,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step353341 : Forces 13 101 14 [1,5,0,2,10,0,8,9,13,11,4,3] [] Required := by
  refine splitGap ?_ step406008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406009⟩, True.intro⟩, True.intro⟩, step406010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262900 : Forces 13 101 13 [1,5,0,2,10,0,8,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step353338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353339⟩, True.intro⟩, True.intro⟩, step353340⟩, True.intro⟩, True.intro⟩, step353341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174804 : Forces 13 101 12 [1,5,0,2,10,0,8,9,0,11,4,3] [] Required := by
  refine advance 3 5 ?_ step262900
  decide +kernel

theorem step108333 : Forces 13 101 11 [1,5,0,2,10,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step174800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174801⟩, True.intro⟩, True.intro⟩, step174802⟩, True.intro⟩, True.intro⟩, step174803⟩, step174804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174805 : Forces 13 101 12 [1,5,0,2,0,10,8,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174806 : Forces 13 101 12 [1,5,11,2,0,10,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262901 : Forces 13 101 13 [1,5,0,2,11,10,8,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262902 : Forces 13 101 13 [1,5,12,2,11,10,8,9,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step262903 : Forces 13 101 13 [1,5,0,2,11,10,8,9,12,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step406011 : Forces 13 101 15 [1,5,0,2,11,10,8,9,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406012 : Forces 13 101 15 [1,5,14,2,11,10,8,9,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406013 : Forces 13 101 15 [1,5,0,2,11,10,8,9,14,12,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353342 : Forces 13 101 14 [1,5,0,2,11,10,8,9,0,12,4,3] [] Required := by
  refine splitGap ?_ step406011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262904 : Forces 13 101 13 [1,5,0,2,11,10,8,9,0,12,4,3] [] Required := by
  refine advance 3 5 ?_ step353342
  decide +kernel

theorem step174807 : Forces 13 101 12 [1,5,0,2,11,10,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step262901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262903⟩, step262904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262905 : Forces 13 101 13 [1,5,0,2,0,10,8,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262906 : Forces 13 101 13 [1,5,12,2,0,10,8,9,11,0,4,3] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step353343 : Forces 13 101 14 [1,5,0,2,12,10,8,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353344 : Forces 13 101 14 [1,5,13,2,12,10,8,9,11,0,4,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step353345 : Forces 13 101 14 [1,5,0,2,12,10,8,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262907 : Forces 13 101 13 [1,5,0,2,12,10,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step353343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262908 : Forces 13 101 13 [1,5,0,2,0,10,8,9,11,12,4,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step174808 : Forces 13 101 12 [1,5,0,2,0,10,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step262905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262906⟩, True.intro⟩, step262907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174809 : Forces 13 101 12 [1,5,0,2,0,10,8,9,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step108334 : Forces 13 101 11 [1,5,0,2,0,10,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step174805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174806⟩, True.intro⟩, step174807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174808⟩, step174809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174810 : Forces 13 101 12 [1,5,0,2,0,0,8,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174811 : Forces 13 101 12 [1,5,11,2,0,0,8,9,10,0,4,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262909 : Forces 13 101 13 [1,5,0,2,11,0,8,9,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step262910 : Forces 13 101 13 [1,5,12,2,11,0,8,9,10,0,4,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step406014 : Forces 13 101 15 [1,5,0,2,11,12,8,9,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406015 : Forces 13 101 15 [1,5,14,2,11,12,8,9,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step406016 : Forces 13 101 15 [1,5,0,2,11,12,8,9,10,14,4,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step353346 : Forces 13 101 14 [1,5,0,2,11,12,8,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step406014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262911 : Forces 13 101 13 [1,5,0,2,11,12,8,9,10,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353346
  decide +kernel

theorem step262912 : Forces 13 101 13 [1,5,0,2,11,0,8,9,10,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step174812 : Forces 13 101 12 [1,5,0,2,11,0,8,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step262909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262910⟩, True.intro⟩, True.intro⟩, step262911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174813 : Forces 13 101 12 [1,5,0,2,0,11,8,9,10,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step262913 : Forces 13 101 13 [1,5,0,2,0,0,8,9,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step262914 : Forces 13 101 13 [1,5,12,2,0,0,8,9,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262915 : Forces 13 101 13 [1,5,0,2,12,0,8,9,10,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step353347 : Forces 13 101 14 [1,5,0,2,0,12,8,9,10,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353348 : Forces 13 101 14 [1,5,13,2,0,12,8,9,10,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353349 : Forces 13 101 14 [1,5,0,2,13,12,8,9,10,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step262916 : Forces 13 101 13 [1,5,0,2,0,12,8,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step353347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353348⟩, True.intro⟩, step353349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174814 : Forces 13 101 12 [1,5,0,2,0,0,8,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step262913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262914⟩, True.intro⟩, step262915⟩, step262916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108335 : Forces 13 101 11 [1,5,0,2,0,0,8,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step174810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174811⟩, True.intro⟩, step174812⟩, step174813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108336 : Forces 13 101 11 [1,5,0,2,0,0,8,9,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56364 : Forces 13 101 10 [1,5,0,2,0,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step108331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108332⟩, True.intro⟩, step108333⟩, step108334⟩, True.intro⟩, True.intro⟩, step108335⟩, step108336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108337 : Forces 13 101 11 [1,5,0,2,0,0,8,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108338 : Forces 13 101 11 [1,5,10,2,0,0,8,0,9,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step174815 : Forces 13 101 12 [1,5,0,2,10,0,8,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174816 : Forces 13 101 12 [1,5,11,2,10,0,8,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353350 : Forces 13 101 14 [1,5,0,2,10,11,8,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353351 : Forces 13 101 14 [1,5,13,2,10,11,8,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step353352 : Forces 13 101 14 [1,5,0,2,10,11,8,13,9,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353353 : Forces 13 101 14 [1,5,0,2,10,11,8,0,9,13,4,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step262917 : Forces 13 101 13 [1,5,0,2,10,11,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step353350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353352⟩, True.intro⟩, step353353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174817 : Forces 13 101 12 [1,5,0,2,10,11,8,0,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262917
  decide +kernel

theorem step353354 : Forces 13 101 14 [1,5,0,2,10,0,8,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353355 : Forces 13 101 14 [1,5,13,2,10,0,8,11,9,0,4,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step406017 : Forces 13 101 15 [1,5,0,2,10,13,8,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406018 : Forces 13 101 15 [1,5,14,2,10,13,8,11,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406019 : Forces 13 101 15 [1,5,0,2,10,13,8,11,9,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353356 : Forces 13 101 14 [1,5,0,2,10,13,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step406017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353357 : Forces 13 101 14 [1,5,0,2,10,0,8,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262918 : Forces 13 101 13 [1,5,0,2,10,0,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step353354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353355⟩, True.intro⟩, True.intro⟩, step353356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174818 : Forces 13 101 12 [1,5,0,2,10,0,8,11,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262918
  decide +kernel

theorem step353358 : Forces 13 101 14 [1,5,0,2,10,0,8,0,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353359 : Forces 13 101 14 [1,5,13,2,10,0,8,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step406020 : Forces 13 101 15 [1,5,0,2,10,13,8,0,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step406021 : Forces 13 101 15 [1,5,14,2,10,13,8,0,9,11,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step406022 : Forces 13 101 15 [1,5,0,2,10,13,8,14,9,11,4,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step353360 : Forces 13 101 14 [1,5,0,2,10,13,8,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step406020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406023 : Forces 13 101 15 [1,5,0,2,10,0,8,13,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406024 : Forces 13 101 15 [1,5,14,2,10,0,8,13,9,11,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step406025 : Forces 13 101 15 [1,5,0,2,10,14,8,13,9,11,4,3] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step353361 : Forces 13 101 14 [1,5,0,2,10,0,8,13,9,11,4,3] [] Required := by
  refine splitGap ?_ step406023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406024⟩, True.intro⟩, True.intro⟩, step406025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262919 : Forces 13 101 13 [1,5,0,2,10,0,8,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step353358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353359⟩, True.intro⟩, True.intro⟩, step353360⟩, True.intro⟩, step353361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174819 : Forces 13 101 12 [1,5,0,2,10,0,8,0,9,11,4,3] [] Required := by
  refine advance 3 5 ?_ step262919
  decide +kernel

theorem step108339 : Forces 13 101 11 [1,5,0,2,10,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step174815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174816⟩, True.intro⟩, True.intro⟩, step174817⟩, True.intro⟩, step174818⟩, True.intro⟩, step174819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174820 : Forces 13 101 12 [1,5,0,2,0,10,8,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174821 : Forces 13 101 12 [1,5,11,2,0,10,8,0,9,0,4,3] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step262920 : Forces 13 101 13 [1,5,0,2,11,10,8,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262921 : Forces 13 101 13 [1,5,12,2,11,10,8,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step262922 : Forces 13 101 13 [1,5,0,2,11,10,8,12,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262923 : Forces 13 101 13 [1,5,0,2,11,10,8,0,9,12,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step174822 : Forces 13 101 12 [1,5,0,2,11,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step262920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262922⟩, True.intro⟩, step262923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262924 : Forces 13 101 13 [1,5,0,2,0,10,8,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262925 : Forces 13 101 13 [1,5,12,2,0,10,8,11,9,0,4,3] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step353362 : Forces 13 101 14 [1,5,0,2,12,10,8,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353363 : Forces 13 101 14 [1,5,13,2,12,10,8,11,9,0,4,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step353364 : Forces 13 101 14 [1,5,0,2,12,10,8,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262926 : Forces 13 101 13 [1,5,0,2,12,10,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step353362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262927 : Forces 13 101 13 [1,5,0,2,0,10,8,11,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174823 : Forces 13 101 12 [1,5,0,2,0,10,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step262924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262925⟩, True.intro⟩, step262926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174824 : Forces 13 101 12 [1,5,0,2,0,10,8,0,9,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step108340 : Forces 13 101 11 [1,5,0,2,0,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step174820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174821⟩, True.intro⟩, step174822⟩, True.intro⟩, True.intro⟩, step174823⟩, True.intro⟩, step174824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174825 : Forces 13 101 12 [1,5,0,2,0,0,8,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174826 : Forces 13 101 12 [1,5,11,2,0,0,8,10,9,0,4,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262928 : Forces 13 101 13 [1,5,0,2,11,0,8,10,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step262929 : Forces 13 101 13 [1,5,12,2,11,0,8,10,9,0,4,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step406026 : Forces 13 101 15 [1,5,0,2,11,12,8,10,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406027 : Forces 13 101 15 [1,5,14,2,11,12,8,10,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step406028 : Forces 13 101 15 [1,5,0,2,11,12,8,10,9,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step353365 : Forces 13 101 14 [1,5,0,2,11,12,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step406026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262930 : Forces 13 101 13 [1,5,0,2,11,12,8,10,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353365
  decide +kernel

theorem step262931 : Forces 13 101 13 [1,5,0,2,11,0,8,10,9,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step174827 : Forces 13 101 12 [1,5,0,2,11,0,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step262928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262929⟩, True.intro⟩, True.intro⟩, step262930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174828 : Forces 13 101 12 [1,5,0,2,0,11,8,10,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step174829 : Forces 13 101 12 [1,5,0,2,0,0,8,10,9,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108341 : Forces 13 101 11 [1,5,0,2,0,0,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step174825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174826⟩, True.intro⟩, step174827⟩, step174828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174830 : Forces 13 101 12 [1,5,0,2,0,0,8,0,9,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174831 : Forces 13 101 12 [1,5,11,2,0,0,8,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262932 : Forces 13 101 13 [1,5,0,2,11,0,8,0,9,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step262933 : Forces 13 101 13 [1,5,12,2,11,0,8,0,9,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262934 : Forces 13 101 13 [1,5,0,2,11,12,8,0,9,10,4,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step262935 : Forces 13 101 13 [1,5,0,2,11,0,8,12,9,10,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step174832 : Forces 13 101 12 [1,5,0,2,11,0,8,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step262932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262933⟩, True.intro⟩, True.intro⟩, step262934⟩, True.intro⟩, step262935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174833 : Forces 13 101 12 [1,5,0,2,0,11,8,0,9,10,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174834 : Forces 13 101 12 [1,5,0,2,0,0,8,11,9,10,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108342 : Forces 13 101 11 [1,5,0,2,0,0,8,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step174830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174831⟩, True.intro⟩, step174832⟩, step174833⟩, True.intro⟩, step174834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56365 : Forces 13 101 10 [1,5,0,2,0,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step108337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108338⟩, True.intro⟩, step108339⟩, step108340⟩, True.intro⟩, step108341⟩, True.intro⟩, step108342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108343 : Forces 13 101 11 [1,5,0,2,0,0,8,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108344 : Forces 13 101 11 [1,5,10,2,0,0,8,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174835 : Forces 13 101 12 [1,5,0,2,10,0,8,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174836 : Forces 13 101 12 [1,5,11,2,10,0,8,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174837 : Forces 13 101 12 [1,5,0,2,10,11,8,0,0,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210),(1,p 0x4210)] ?_
  decide +kernel

theorem step406029 : Forces 13 101 15 [1,5,0,2,10,0,8,11,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406030 : Forces 13 101 15 [1,5,14,2,10,0,8,11,0,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step433045 : Forces 13 101 16 [1,5,0,2,10,14,8,11,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433046 : Forces 13 101 16 [1,5,15,2,10,14,8,11,0,9,4,3] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step433047 : Forces 13 101 16 [1,5,0,2,10,14,8,11,15,9,4,3] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step406031 : Forces 13 101 15 [1,5,0,2,10,14,8,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step433045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406032 : Forces 13 101 15 [1,5,0,2,10,0,8,11,14,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step353366 : Forces 13 101 14 [1,5,0,2,10,0,8,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step406029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406030⟩, True.intro⟩, True.intro⟩, step406031⟩, True.intro⟩, True.intro⟩, step406032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262936 : Forces 13 101 13 [1,5,0,2,10,0,8,11,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353366
  decide +kernel

theorem step174838 : Forces 13 101 12 [1,5,0,2,10,0,8,11,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step262936
  decide +kernel

theorem step174839 : Forces 13 101 12 [1,5,0,2,10,0,8,0,11,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step108345 : Forces 13 101 11 [1,5,0,2,10,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step174835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174836⟩, True.intro⟩, True.intro⟩, step174837⟩, True.intro⟩, step174838⟩, step174839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174840 : Forces 13 101 12 [1,5,0,2,0,10,8,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174841 : Forces 13 101 12 [1,5,11,2,0,10,8,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174842 : Forces 13 101 12 [1,5,0,2,11,10,8,0,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262937 : Forces 13 101 13 [1,5,0,2,0,10,8,11,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262938 : Forces 13 101 13 [1,5,12,2,0,10,8,11,0,9,4,3] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step433048 : Forces 13 101 16 [1,5,0,2,12,10,8,11,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433049 : Forces 13 101 16 [1,5,15,2,12,10,8,11,0,9,4,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step433050 : Forces 13 101 16 [1,5,0,2,12,10,8,11,15,9,4,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step406033 : Forces 13 101 15 [1,5,0,2,12,10,8,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step433048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353367 : Forces 13 101 14 [1,5,0,2,12,10,8,11,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step406033
  decide +kernel

theorem step262939 : Forces 13 101 13 [1,5,0,2,12,10,8,11,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353367
  decide +kernel

theorem step406034 : Forces 13 101 15 [1,5,0,2,0,10,8,11,12,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406035 : Forces 13 101 15 [1,5,14,2,0,10,8,11,12,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step406036 : Forces 13 101 15 [1,5,0,2,14,10,8,11,12,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step353368 : Forces 13 101 14 [1,5,0,2,0,10,8,11,12,9,4,3] [] Required := by
  refine splitGap ?_ step406034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406035⟩, True.intro⟩, step406036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262940 : Forces 13 101 13 [1,5,0,2,0,10,8,11,12,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353368
  decide +kernel

theorem step174843 : Forces 13 101 12 [1,5,0,2,0,10,8,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step262937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262938⟩, True.intro⟩, step262939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262941 : Forces 13 101 13 [1,5,0,2,0,10,8,0,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262942 : Forces 13 101 13 [1,5,12,2,0,10,8,0,11,9,4,3] [] Required := by
  refine collision 0 4 8 10 20 ?_
  decide +kernel

theorem step262943 : Forces 13 101 13 [1,5,0,2,12,10,8,0,11,9,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step262944 : Forces 13 101 13 [1,5,0,2,0,10,8,12,11,9,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174844 : Forces 13 101 12 [1,5,0,2,0,10,8,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step262941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262942⟩, True.intro⟩, step262943⟩, True.intro⟩, True.intro⟩, step262944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108346 : Forces 13 101 11 [1,5,0,2,0,10,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step174840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174841⟩, True.intro⟩, step174842⟩, True.intro⟩, True.intro⟩, step174843⟩, step174844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174845 : Forces 13 101 12 [1,5,0,2,0,0,8,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174846 : Forces 13 101 12 [1,5,11,2,0,0,8,10,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174847 : Forces 13 101 12 [1,5,0,2,11,0,8,10,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262945 : Forces 13 101 13 [1,5,0,2,0,11,8,10,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262946 : Forces 13 101 13 [1,5,12,2,0,11,8,10,0,9,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step433051 : Forces 13 101 16 [1,5,0,2,12,11,8,10,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433052 : Forces 13 101 16 [1,5,15,2,12,11,8,10,0,9,4,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step433053 : Forces 13 101 16 [1,5,0,2,12,11,8,10,15,9,4,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step406037 : Forces 13 101 15 [1,5,0,2,12,11,8,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step433051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353369 : Forces 13 101 14 [1,5,0,2,12,11,8,10,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step406037
  decide +kernel

theorem step262947 : Forces 13 101 13 [1,5,0,2,12,11,8,10,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353369
  decide +kernel

theorem step406038 : Forces 13 101 15 [1,5,0,2,0,11,8,10,12,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406039 : Forces 13 101 15 [1,5,14,2,0,11,8,10,12,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step406040 : Forces 13 101 15 [1,5,0,2,14,11,8,10,12,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step353370 : Forces 13 101 14 [1,5,0,2,0,11,8,10,12,9,4,3] [] Required := by
  refine splitGap ?_ step406038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406039⟩, True.intro⟩, step406040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262948 : Forces 13 101 13 [1,5,0,2,0,11,8,10,12,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353370
  decide +kernel

theorem step174848 : Forces 13 101 12 [1,5,0,2,0,11,8,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step262945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262946⟩, True.intro⟩, step262947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262949 : Forces 13 101 13 [1,5,0,2,0,0,8,10,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step262950 : Forces 13 101 13 [1,5,12,2,0,0,8,10,11,9,4,3] [] Required := by
  refine collision 0 4 8 10 20 ?_
  decide +kernel

theorem step262951 : Forces 13 101 13 [1,5,0,2,12,0,8,10,11,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step262952 : Forces 13 101 13 [1,5,0,2,0,12,8,10,11,9,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174849 : Forces 13 101 12 [1,5,0,2,0,0,8,10,11,9,4,3] [] Required := by
  refine splitGap ?_ step262949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262950⟩, True.intro⟩, step262951⟩, step262952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108347 : Forces 13 101 11 [1,5,0,2,0,0,8,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step174845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174846⟩, True.intro⟩, step174847⟩, step174848⟩, True.intro⟩, True.intro⟩, step174849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174850 : Forces 13 101 12 [1,5,0,2,0,0,8,0,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174851 : Forces 13 101 12 [1,5,11,2,0,0,8,0,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174852 : Forces 13 101 12 [1,5,0,2,11,0,8,0,10,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174853 : Forces 13 101 12 [1,5,0,2,0,11,8,0,10,9,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174854 : Forces 13 101 12 [1,5,0,2,0,0,8,11,10,9,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108348 : Forces 13 101 11 [1,5,0,2,0,0,8,0,10,9,4,3] [] Required := by
  refine splitGap ?_ step174850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174851⟩, True.intro⟩, step174852⟩, step174853⟩, True.intro⟩, step174854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56366 : Forces 13 101 10 [1,5,0,2,0,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step108343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108344⟩, True.intro⟩, step108345⟩, step108346⟩, True.intro⟩, step108347⟩, step108348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25485 : Forces 13 101 9 [1,5,0,2,0,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step56360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56361⟩, True.intro⟩, step56362⟩, step56363⟩, True.intro⟩, step56364⟩, step56365⟩, step56366⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
