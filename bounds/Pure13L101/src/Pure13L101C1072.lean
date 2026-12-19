import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34760 : Forces 13 101 9 [1,4,0,3,0,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step34761 : Forces 13 101 9 [1,4,8,3,0,0,6,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step133875 : Forces 13 101 11 [1,4,0,3,8,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step133876 : Forces 13 101 11 [1,4,10,3,8,0,6,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step133877 : Forces 13 101 11 [1,4,0,3,8,10,6,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step302053 : Forces 13 101 13 [1,4,0,3,8,0,6,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302054 : Forces 13 101 13 [1,4,12,3,8,0,6,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302055 : Forces 13 101 13 [1,4,0,3,8,12,6,10,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step376469 : Forces 13 101 14 [1,4,0,3,8,0,6,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376470 : Forces 13 101 14 [1,4,13,3,8,0,6,10,12,0,7,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step417928 : Forces 13 101 15 [1,4,0,3,8,13,6,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417929 : Forces 13 101 15 [1,4,14,3,8,13,6,10,12,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step417930 : Forces 13 101 15 [1,4,0,3,8,13,6,10,12,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step376471 : Forces 13 101 14 [1,4,0,3,8,13,6,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step417928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376472 : Forces 13 101 14 [1,4,0,3,8,0,6,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step302056 : Forces 13 101 13 [1,4,0,3,8,0,6,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step376469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376470⟩, True.intro⟩, True.intro⟩, step376471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376473 : Forces 13 101 14 [1,4,0,3,8,0,6,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step376474 : Forces 13 101 14 [1,4,13,3,8,0,6,10,0,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376475 : Forces 13 101 14 [1,4,0,3,8,13,6,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417931 : Forces 13 101 15 [1,4,0,3,8,0,6,10,13,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417932 : Forces 13 101 15 [1,4,14,3,8,0,6,10,13,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step417933 : Forces 13 101 15 [1,4,0,3,8,14,6,10,13,12,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step376476 : Forces 13 101 14 [1,4,0,3,8,0,6,10,13,12,7,2] [] Required := by
  refine splitGap ?_ step417931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417932⟩, True.intro⟩, True.intro⟩, step417933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302057 : Forces 13 101 13 [1,4,0,3,8,0,6,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step376473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376474⟩, True.intro⟩, True.intro⟩, step376475⟩, True.intro⟩, True.intro⟩, step376476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209822 : Forces 13 101 12 [1,4,0,3,8,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step302053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302054⟩, True.intro⟩, True.intro⟩, step302055⟩, True.intro⟩, True.intro⟩, step302056⟩, step302057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133878 : Forces 13 101 11 [1,4,0,3,8,0,6,10,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step209822
  decide +kernel

theorem step302058 : Forces 13 101 13 [1,4,0,3,8,0,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302059 : Forces 13 101 13 [1,4,12,3,8,0,6,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step376477 : Forces 13 101 14 [1,4,0,3,8,12,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376478 : Forces 13 101 14 [1,4,13,3,8,12,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step376479 : Forces 13 101 14 [1,4,0,3,8,12,6,13,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step376480 : Forces 13 101 14 [1,4,0,3,8,12,6,0,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step302060 : Forces 13 101 13 [1,4,0,3,8,12,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step376477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376479⟩, True.intro⟩, step376480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376481 : Forces 13 101 14 [1,4,0,3,8,0,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376482 : Forces 13 101 14 [1,4,13,3,8,0,6,12,10,0,7,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step417934 : Forces 13 101 15 [1,4,0,3,8,13,6,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417935 : Forces 13 101 15 [1,4,14,3,8,13,6,12,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step417936 : Forces 13 101 15 [1,4,0,3,8,13,6,12,10,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step376483 : Forces 13 101 14 [1,4,0,3,8,13,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step417934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376484 : Forces 13 101 14 [1,4,0,3,8,0,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step302061 : Forces 13 101 13 [1,4,0,3,8,0,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step376481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376482⟩, True.intro⟩, True.intro⟩, step376483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376485 : Forces 13 101 14 [1,4,0,3,8,0,6,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376486 : Forces 13 101 14 [1,4,13,3,8,0,6,0,10,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376487 : Forces 13 101 14 [1,4,0,3,8,13,6,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step376488 : Forces 13 101 14 [1,4,0,3,8,0,6,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step302062 : Forces 13 101 13 [1,4,0,3,8,0,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step376485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376486⟩, True.intro⟩, True.intro⟩, step376487⟩, True.intro⟩, step376488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209823 : Forces 13 101 12 [1,4,0,3,8,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step302058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302059⟩, True.intro⟩, True.intro⟩, step302060⟩, True.intro⟩, step302061⟩, True.intro⟩, step302062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133879 : Forces 13 101 11 [1,4,0,3,8,0,6,0,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step209823
  decide +kernel

theorem step302063 : Forces 13 101 13 [1,4,0,3,8,0,6,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302064 : Forces 13 101 13 [1,4,12,3,8,0,6,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step376489 : Forces 13 101 14 [1,4,0,3,8,12,6,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step376490 : Forces 13 101 14 [1,4,13,3,8,12,6,0,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376491 : Forces 13 101 14 [1,4,0,3,8,12,6,13,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step376492 : Forces 13 101 14 [1,4,0,3,8,12,6,0,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step302065 : Forces 13 101 13 [1,4,0,3,8,12,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step376489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376491⟩, step376492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376493 : Forces 13 101 14 [1,4,0,3,8,0,6,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step376494 : Forces 13 101 14 [1,4,13,3,8,0,6,12,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376495 : Forces 13 101 14 [1,4,0,3,8,13,6,12,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step417937 : Forces 13 101 15 [1,4,0,3,8,0,6,12,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417938 : Forces 13 101 15 [1,4,14,3,8,0,6,12,13,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417939 : Forces 13 101 15 [1,4,0,3,8,14,6,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step376496 : Forces 13 101 14 [1,4,0,3,8,0,6,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step417937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417938⟩, True.intro⟩, True.intro⟩, step417939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302066 : Forces 13 101 13 [1,4,0,3,8,0,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step376493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376494⟩, True.intro⟩, True.intro⟩, step376495⟩, True.intro⟩, True.intro⟩, step376496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376497 : Forces 13 101 14 [1,4,0,3,8,0,6,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376498 : Forces 13 101 14 [1,4,13,3,8,0,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376499 : Forces 13 101 14 [1,4,0,3,8,13,6,0,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step376500 : Forces 13 101 14 [1,4,0,3,8,0,6,13,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step302067 : Forces 13 101 13 [1,4,0,3,8,0,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step376497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376498⟩, True.intro⟩, True.intro⟩, step376499⟩, True.intro⟩, step376500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209824 : Forces 13 101 12 [1,4,0,3,8,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step302063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302064⟩, True.intro⟩, True.intro⟩, step302065⟩, True.intro⟩, step302066⟩, step302067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133880 : Forces 13 101 11 [1,4,0,3,8,0,6,0,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step209824
  decide +kernel

theorem step74207 : Forces 13 101 10 [1,4,0,3,8,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step133875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133876⟩, True.intro⟩, True.intro⟩, step133877⟩, True.intro⟩, step133878⟩, step133879⟩, step133880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34762 : Forces 13 101 9 [1,4,0,3,8,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74207
  decide +kernel

theorem step133881 : Forces 13 101 11 [1,4,0,3,0,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step133882 : Forces 13 101 11 [1,4,10,3,0,8,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step209825 : Forces 13 101 12 [1,4,0,3,10,8,6,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step209826 : Forces 13 101 12 [1,4,11,3,10,8,6,0,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step302068 : Forces 13 101 13 [1,4,0,3,10,8,6,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302069 : Forces 13 101 13 [1,4,12,3,10,8,6,11,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302070 : Forces 13 101 13 [1,4,0,3,10,8,6,11,12,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step302071 : Forces 13 101 13 [1,4,0,3,10,8,6,11,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step209827 : Forces 13 101 12 [1,4,0,3,10,8,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step302068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302070⟩, step302071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302072 : Forces 13 101 13 [1,4,0,3,10,8,6,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302073 : Forces 13 101 13 [1,4,12,3,10,8,6,0,11,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step302074 : Forces 13 101 13 [1,4,0,3,10,8,6,12,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step302075 : Forces 13 101 13 [1,4,0,3,10,8,6,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step209828 : Forces 13 101 12 [1,4,0,3,10,8,6,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step302072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302074⟩, True.intro⟩, step302075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209829 : Forces 13 101 12 [1,4,0,3,10,8,6,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step133883 : Forces 13 101 11 [1,4,0,3,10,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step209825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209827⟩, step209828⟩, step209829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209830 : Forces 13 101 12 [1,4,0,3,0,8,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209831 : Forces 13 101 12 [1,4,11,3,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step209832 : Forces 13 101 12 [1,4,0,3,11,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step302076 : Forces 13 101 13 [1,4,0,3,0,8,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302077 : Forces 13 101 13 [1,4,12,3,0,8,6,10,11,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step376501 : Forces 13 101 14 [1,4,0,3,12,8,6,10,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376502 : Forces 13 101 14 [1,4,13,3,12,8,6,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step376503 : Forces 13 101 14 [1,4,0,3,12,8,6,10,11,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step302078 : Forces 13 101 13 [1,4,0,3,12,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step376501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302079 : Forces 13 101 13 [1,4,0,3,0,8,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209833 : Forces 13 101 12 [1,4,0,3,0,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step302076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302077⟩, True.intro⟩, step302078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302080 : Forces 13 101 13 [1,4,0,3,0,8,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302081 : Forces 13 101 13 [1,4,12,3,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302082 : Forces 13 101 13 [1,4,0,3,12,8,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376504 : Forces 13 101 14 [1,4,0,3,0,8,6,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376505 : Forces 13 101 14 [1,4,13,3,0,8,6,10,12,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376506 : Forces 13 101 14 [1,4,0,3,13,8,6,10,12,11,7,2] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step302083 : Forces 13 101 13 [1,4,0,3,0,8,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step376504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376505⟩, True.intro⟩, step376506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209834 : Forces 13 101 12 [1,4,0,3,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step302080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302081⟩, True.intro⟩, step302082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133884 : Forces 13 101 11 [1,4,0,3,0,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step209830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209831⟩, True.intro⟩, step209832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209833⟩, step209834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209835 : Forces 13 101 12 [1,4,0,3,0,8,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209836 : Forces 13 101 12 [1,4,11,3,0,8,6,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step209837 : Forces 13 101 12 [1,4,0,3,11,8,6,0,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step302084 : Forces 13 101 13 [1,4,0,3,0,8,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302085 : Forces 13 101 13 [1,4,12,3,0,8,6,11,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step376507 : Forces 13 101 14 [1,4,0,3,12,8,6,11,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376508 : Forces 13 101 14 [1,4,13,3,12,8,6,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step376509 : Forces 13 101 14 [1,4,0,3,12,8,6,11,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step302086 : Forces 13 101 13 [1,4,0,3,12,8,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step376507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302087 : Forces 13 101 13 [1,4,0,3,0,8,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209838 : Forces 13 101 12 [1,4,0,3,0,8,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step302084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302085⟩, True.intro⟩, step302086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302088 : Forces 13 101 13 [1,4,0,3,0,8,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302089 : Forces 13 101 13 [1,4,12,3,0,8,6,0,10,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302090 : Forces 13 101 13 [1,4,0,3,12,8,6,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step302091 : Forces 13 101 13 [1,4,0,3,0,8,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step209839 : Forces 13 101 12 [1,4,0,3,0,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step302088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302089⟩, True.intro⟩, step302090⟩, True.intro⟩, True.intro⟩, step302091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133885 : Forces 13 101 11 [1,4,0,3,0,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step209835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209836⟩, True.intro⟩, step209837⟩, True.intro⟩, True.intro⟩, step209838⟩, True.intro⟩, step209839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209840 : Forces 13 101 12 [1,4,0,3,0,8,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step209841 : Forces 13 101 12 [1,4,11,3,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209842 : Forces 13 101 12 [1,4,0,3,11,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step209843 : Forces 13 101 12 [1,4,0,3,0,8,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step302092 : Forces 13 101 13 [1,4,0,3,0,8,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302093 : Forces 13 101 13 [1,4,12,3,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step376510 : Forces 13 101 14 [1,4,0,3,12,8,6,0,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step376511 : Forces 13 101 14 [1,4,13,3,12,8,6,0,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376512 : Forces 13 101 14 [1,4,0,3,12,8,6,13,11,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step302094 : Forces 13 101 13 [1,4,0,3,12,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step376510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376513 : Forces 13 101 14 [1,4,0,3,0,8,6,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376514 : Forces 13 101 14 [1,4,13,3,0,8,6,12,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376515 : Forces 13 101 14 [1,4,0,3,13,8,6,12,11,10,7,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step302095 : Forces 13 101 13 [1,4,0,3,0,8,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step376513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376514⟩, True.intro⟩, step376515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209844 : Forces 13 101 12 [1,4,0,3,0,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step302092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302093⟩, True.intro⟩, step302094⟩, True.intro⟩, True.intro⟩, step302095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133886 : Forces 13 101 11 [1,4,0,3,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step209840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209841⟩, True.intro⟩, step209842⟩, True.intro⟩, True.intro⟩, step209843⟩, step209844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74208 : Forces 13 101 10 [1,4,0,3,0,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step133881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133882⟩, True.intro⟩, step133883⟩, True.intro⟩, True.intro⟩, step133884⟩, step133885⟩, step133886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34763 : Forces 13 101 9 [1,4,0,3,0,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74208
  decide +kernel

theorem step133887 : Forces 13 101 11 [1,4,0,3,0,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step133888 : Forces 13 101 11 [1,4,10,3,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step209845 : Forces 13 101 12 [1,4,0,3,10,0,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step209846 : Forces 13 101 12 [1,4,11,3,10,0,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step302096 : Forces 13 101 13 [1,4,0,3,10,11,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302097 : Forces 13 101 13 [1,4,12,3,10,11,6,8,0,0,7,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step302098 : Forces 13 101 13 [1,4,0,3,10,11,6,8,12,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302099 : Forces 13 101 13 [1,4,0,3,10,11,6,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step209847 : Forces 13 101 12 [1,4,0,3,10,11,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step302096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302098⟩, step302099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302100 : Forces 13 101 13 [1,4,0,3,10,0,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302101 : Forces 13 101 13 [1,4,12,3,10,0,6,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302102 : Forces 13 101 13 [1,4,0,3,10,12,6,8,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302103 : Forces 13 101 13 [1,4,0,3,10,0,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209848 : Forces 13 101 12 [1,4,0,3,10,0,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step302100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302101⟩, True.intro⟩, True.intro⟩, step302102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302104 : Forces 13 101 13 [1,4,0,3,10,0,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302105 : Forces 13 101 13 [1,4,12,3,10,0,6,8,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302106 : Forces 13 101 13 [1,4,0,3,10,12,6,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step302107 : Forces 13 101 13 [1,4,0,3,10,0,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step209849 : Forces 13 101 12 [1,4,0,3,10,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step302104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302105⟩, True.intro⟩, True.intro⟩, step302106⟩, True.intro⟩, True.intro⟩, step302107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133889 : Forces 13 101 11 [1,4,0,3,10,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step209845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209846⟩, True.intro⟩, True.intro⟩, step209847⟩, True.intro⟩, True.intro⟩, step209848⟩, step209849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209850 : Forces 13 101 12 [1,4,0,3,0,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209851 : Forces 13 101 12 [1,4,11,3,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step209852 : Forces 13 101 12 [1,4,0,3,11,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step302108 : Forces 13 101 13 [1,4,0,3,0,10,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302109 : Forces 13 101 13 [1,4,12,3,0,10,6,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302110 : Forces 13 101 13 [1,4,0,3,12,10,6,8,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302111 : Forces 13 101 13 [1,4,0,3,0,10,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209853 : Forces 13 101 12 [1,4,0,3,0,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step302108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302109⟩, True.intro⟩, step302110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302112 : Forces 13 101 13 [1,4,0,3,0,10,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302113 : Forces 13 101 13 [1,4,12,3,0,10,6,8,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step376516 : Forces 13 101 14 [1,4,0,3,12,10,6,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376517 : Forces 13 101 14 [1,4,13,3,12,10,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376518 : Forces 13 101 14 [1,4,0,3,12,10,6,8,13,11,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step302114 : Forces 13 101 13 [1,4,0,3,12,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step376516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302115 : Forces 13 101 13 [1,4,0,3,0,10,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step209854 : Forces 13 101 12 [1,4,0,3,0,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step302112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302113⟩, True.intro⟩, step302114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133890 : Forces 13 101 11 [1,4,0,3,0,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step209850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209851⟩, True.intro⟩, step209852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209853⟩, step209854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209855 : Forces 13 101 12 [1,4,0,3,0,0,6,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step209856 : Forces 13 101 12 [1,4,11,3,0,0,6,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step209857 : Forces 13 101 12 [1,4,0,3,11,0,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step302116 : Forces 13 101 13 [1,4,0,3,0,11,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302117 : Forces 13 101 13 [1,4,12,3,0,11,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step376519 : Forces 13 101 14 [1,4,0,3,12,11,6,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376520 : Forces 13 101 14 [1,4,13,3,12,11,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step376521 : Forces 13 101 14 [1,4,0,3,12,11,6,8,10,13,7,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step302118 : Forces 13 101 13 [1,4,0,3,12,11,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step376519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376522 : Forces 13 101 14 [1,4,0,3,0,11,6,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376523 : Forces 13 101 14 [1,4,13,3,0,11,6,8,10,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376524 : Forces 13 101 14 [1,4,0,3,13,11,6,8,10,12,7,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step302119 : Forces 13 101 13 [1,4,0,3,0,11,6,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step376522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376523⟩, True.intro⟩, step376524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209858 : Forces 13 101 12 [1,4,0,3,0,11,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step302116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302117⟩, True.intro⟩, step302118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209859 : Forces 13 101 12 [1,4,0,3,0,0,6,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step133891 : Forces 13 101 11 [1,4,0,3,0,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step209855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209856⟩, True.intro⟩, step209857⟩, step209858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209860 : Forces 13 101 12 [1,4,0,3,0,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step209861 : Forces 13 101 12 [1,4,11,3,0,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209862 : Forces 13 101 12 [1,4,0,3,11,0,6,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step209863 : Forces 13 101 12 [1,4,0,3,0,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step209864 : Forces 13 101 12 [1,4,0,3,0,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step133892 : Forces 13 101 11 [1,4,0,3,0,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step209860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209861⟩, True.intro⟩, step209862⟩, step209863⟩, True.intro⟩, True.intro⟩, step209864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74209 : Forces 13 101 10 [1,4,0,3,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step133887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133888⟩, True.intro⟩, step133889⟩, step133890⟩, True.intro⟩, True.intro⟩, step133891⟩, step133892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34764 : Forces 13 101 9 [1,4,0,3,0,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74209
  decide +kernel

theorem step133893 : Forces 13 101 11 [1,4,0,3,0,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step133894 : Forces 13 101 11 [1,4,10,3,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step209865 : Forces 13 101 12 [1,4,0,3,10,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step209866 : Forces 13 101 12 [1,4,11,3,10,0,6,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step302120 : Forces 13 101 13 [1,4,0,3,10,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302121 : Forces 13 101 13 [1,4,12,3,10,11,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step417940 : Forces 13 101 15 [1,4,0,3,10,11,6,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417941 : Forces 13 101 15 [1,4,14,3,10,11,6,12,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step417942 : Forces 13 101 15 [1,4,0,3,10,11,6,12,8,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step376525 : Forces 13 101 14 [1,4,0,3,10,11,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step417940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302122 : Forces 13 101 13 [1,4,0,3,10,11,6,12,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step376525
  decide +kernel

theorem step302123 : Forces 13 101 13 [1,4,0,3,10,11,6,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step209867 : Forces 13 101 12 [1,4,0,3,10,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step302120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302122⟩, True.intro⟩, step302123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302124 : Forces 13 101 13 [1,4,0,3,10,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302125 : Forces 13 101 13 [1,4,12,3,10,0,6,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302126 : Forces 13 101 13 [1,4,0,3,10,12,6,11,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302127 : Forces 13 101 13 [1,4,0,3,10,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209868 : Forces 13 101 12 [1,4,0,3,10,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step302124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302125⟩, True.intro⟩, True.intro⟩, step302126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302128 : Forces 13 101 13 [1,4,0,3,10,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302129 : Forces 13 101 13 [1,4,12,3,10,0,6,0,8,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302130 : Forces 13 101 13 [1,4,0,3,10,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step302131 : Forces 13 101 13 [1,4,0,3,10,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step209869 : Forces 13 101 12 [1,4,0,3,10,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step302128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302129⟩, True.intro⟩, True.intro⟩, step302130⟩, True.intro⟩, step302131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133895 : Forces 13 101 11 [1,4,0,3,10,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step209865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209866⟩, True.intro⟩, True.intro⟩, step209867⟩, True.intro⟩, step209868⟩, True.intro⟩, step209869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209870 : Forces 13 101 12 [1,4,0,3,0,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209871 : Forces 13 101 12 [1,4,11,3,0,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302132 : Forces 13 101 13 [1,4,0,3,11,10,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302133 : Forces 13 101 13 [1,4,12,3,11,10,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step376526 : Forces 13 101 14 [1,4,0,3,11,10,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376527 : Forces 13 101 14 [1,4,13,3,11,10,6,12,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step376528 : Forces 13 101 14 [1,4,0,3,11,10,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step302134 : Forces 13 101 13 [1,4,0,3,11,10,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step376526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302135 : Forces 13 101 13 [1,4,0,3,11,10,6,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step209872 : Forces 13 101 12 [1,4,0,3,11,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step302132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302134⟩, True.intro⟩, step302135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302136 : Forces 13 101 13 [1,4,0,3,0,10,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302137 : Forces 13 101 13 [1,4,12,3,0,10,6,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302138 : Forces 13 101 13 [1,4,0,3,12,10,6,11,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302139 : Forces 13 101 13 [1,4,0,3,0,10,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209873 : Forces 13 101 12 [1,4,0,3,0,10,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step302136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302137⟩, True.intro⟩, step302138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302140 : Forces 13 101 13 [1,4,0,3,0,10,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302141 : Forces 13 101 13 [1,4,12,3,0,10,6,0,8,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302142 : Forces 13 101 13 [1,4,0,3,12,10,6,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step302143 : Forces 13 101 13 [1,4,0,3,0,10,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step209874 : Forces 13 101 12 [1,4,0,3,0,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step302140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302141⟩, True.intro⟩, step302142⟩, True.intro⟩, True.intro⟩, step302143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133896 : Forces 13 101 11 [1,4,0,3,0,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step209870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209871⟩, True.intro⟩, step209872⟩, True.intro⟩, True.intro⟩, step209873⟩, True.intro⟩, step209874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209875 : Forces 13 101 12 [1,4,0,3,0,0,6,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step209876 : Forces 13 101 12 [1,4,11,3,0,0,6,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step302144 : Forces 13 101 13 [1,4,0,3,11,0,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302145 : Forces 13 101 13 [1,4,12,3,11,0,6,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302146 : Forces 13 101 13 [1,4,0,3,11,12,6,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step302147 : Forces 13 101 13 [1,4,0,3,11,0,6,10,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step209877 : Forces 13 101 12 [1,4,0,3,11,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step302144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302145⟩, True.intro⟩, True.intro⟩, step302146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302148 : Forces 13 101 13 [1,4,0,3,0,11,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302149 : Forces 13 101 13 [1,4,12,3,0,11,6,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step376529 : Forces 13 101 14 [1,4,0,3,12,11,6,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376530 : Forces 13 101 14 [1,4,13,3,12,11,6,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step376531 : Forces 13 101 14 [1,4,0,3,12,11,6,10,8,13,7,2] [] Required := by
  refine priced 9 [(1,p 0x2c518828c2)] ?_
  decide +kernel

theorem step302150 : Forces 13 101 13 [1,4,0,3,12,11,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step376529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302151 : Forces 13 101 13 [1,4,0,3,0,11,6,10,8,12,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step209878 : Forces 13 101 12 [1,4,0,3,0,11,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step302148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302149⟩, True.intro⟩, step302150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209879 : Forces 13 101 12 [1,4,0,3,0,0,6,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step133897 : Forces 13 101 11 [1,4,0,3,0,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step209875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209876⟩, True.intro⟩, step209877⟩, step209878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209880 : Forces 13 101 12 [1,4,0,3,0,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step209881 : Forces 13 101 12 [1,4,11,3,0,0,6,0,8,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302152 : Forces 13 101 13 [1,4,0,3,11,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302153 : Forces 13 101 13 [1,4,12,3,11,0,6,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302154 : Forces 13 101 13 [1,4,0,3,11,12,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step302155 : Forces 13 101 13 [1,4,0,3,11,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step209882 : Forces 13 101 12 [1,4,0,3,11,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step302152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302153⟩, True.intro⟩, True.intro⟩, step302154⟩, True.intro⟩, step302155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209883 : Forces 13 101 12 [1,4,0,3,0,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step209884 : Forces 13 101 12 [1,4,0,3,0,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step133898 : Forces 13 101 11 [1,4,0,3,0,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step209880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209881⟩, True.intro⟩, step209882⟩, step209883⟩, True.intro⟩, step209884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74210 : Forces 13 101 10 [1,4,0,3,0,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step133893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133894⟩, True.intro⟩, step133895⟩, step133896⟩, True.intro⟩, step133897⟩, True.intro⟩, step133898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34765 : Forces 13 101 9 [1,4,0,3,0,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74210
  decide +kernel

theorem step133899 : Forces 13 101 11 [1,4,0,3,0,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step133900 : Forces 13 101 11 [1,4,10,3,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step209885 : Forces 13 101 12 [1,4,0,3,10,0,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step209886 : Forces 13 101 12 [1,4,11,3,10,0,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209887 : Forces 13 101 12 [1,4,0,3,10,11,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step209888 : Forces 13 101 12 [1,4,0,3,10,0,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step302156 : Forces 13 101 13 [1,4,0,3,10,0,6,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302157 : Forces 13 101 13 [1,4,12,3,10,0,6,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302158 : Forces 13 101 13 [1,4,0,3,10,12,6,0,11,8,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step417943 : Forces 13 101 15 [1,4,0,3,10,0,6,12,11,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417944 : Forces 13 101 15 [1,4,14,3,10,0,6,12,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step446604 : Forces 13 101 17 [1,4,0,3,10,14,6,12,11,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446605 : Forces 13 101 17 [1,4,16,3,10,14,6,12,11,8,7,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step438440 : Forces 13 101 16 [1,4,0,3,10,14,6,12,11,8,7,2] [] Required := by
  refine splitGap ?_ step446604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417945 : Forces 13 101 15 [1,4,0,3,10,14,6,12,11,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438440
  decide +kernel

theorem step376532 : Forces 13 101 14 [1,4,0,3,10,0,6,12,11,8,7,2] [] Required := by
  refine splitGap ?_ step417943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417944⟩, True.intro⟩, True.intro⟩, step417945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302159 : Forces 13 101 13 [1,4,0,3,10,0,6,12,11,8,7,2] [] Required := by
  refine advance 3 5 ?_ step376532
  decide +kernel

theorem step209889 : Forces 13 101 12 [1,4,0,3,10,0,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step302156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302157⟩, True.intro⟩, True.intro⟩, step302158⟩, True.intro⟩, step302159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133901 : Forces 13 101 11 [1,4,0,3,10,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step209885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209886⟩, True.intro⟩, True.intro⟩, step209887⟩, True.intro⟩, step209888⟩, step209889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209890 : Forces 13 101 12 [1,4,0,3,0,10,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step209891 : Forces 13 101 12 [1,4,11,3,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302160 : Forces 13 101 13 [1,4,0,3,11,10,6,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step302161 : Forces 13 101 13 [1,4,12,3,11,10,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376533 : Forces 13 101 14 [1,4,0,3,11,10,6,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376534 : Forces 13 101 14 [1,4,13,3,11,10,6,12,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376535 : Forces 13 101 14 [1,4,0,3,11,10,6,12,13,8,7,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step302162 : Forces 13 101 13 [1,4,0,3,11,10,6,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step376533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302163 : Forces 13 101 13 [1,4,0,3,11,10,6,0,12,8,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step209892 : Forces 13 101 12 [1,4,0,3,11,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step302160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302162⟩, step302163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209893 : Forces 13 101 12 [1,4,0,3,0,10,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step302164 : Forces 13 101 13 [1,4,0,3,0,10,6,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302165 : Forces 13 101 13 [1,4,12,3,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302166 : Forces 13 101 13 [1,4,0,3,12,10,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302167 : Forces 13 101 13 [1,4,0,3,0,10,6,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step209894 : Forces 13 101 12 [1,4,0,3,0,10,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step302164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302165⟩, True.intro⟩, step302166⟩, True.intro⟩, True.intro⟩, step302167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133902 : Forces 13 101 11 [1,4,0,3,0,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step209890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209891⟩, True.intro⟩, step209892⟩, True.intro⟩, True.intro⟩, step209893⟩, step209894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209895 : Forces 13 101 12 [1,4,0,3,0,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step209896 : Forces 13 101 12 [1,4,11,3,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302168 : Forces 13 101 13 [1,4,0,3,11,0,6,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302169 : Forces 13 101 13 [1,4,12,3,11,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376536 : Forces 13 101 14 [1,4,0,3,11,12,6,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376537 : Forces 13 101 14 [1,4,13,3,11,12,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376538 : Forces 13 101 14 [1,4,0,3,11,12,6,10,13,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step302170 : Forces 13 101 13 [1,4,0,3,11,12,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step376536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376539 : Forces 13 101 14 [1,4,0,3,11,0,6,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step376540 : Forces 13 101 14 [1,4,13,3,11,0,6,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376541 : Forces 13 101 14 [1,4,0,3,11,13,6,10,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step302171 : Forces 13 101 13 [1,4,0,3,11,0,6,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step376539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376540⟩, True.intro⟩, True.intro⟩, step376541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209897 : Forces 13 101 12 [1,4,0,3,11,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step302168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302169⟩, True.intro⟩, True.intro⟩, step302170⟩, True.intro⟩, True.intro⟩, step302171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209898 : Forces 13 101 12 [1,4,0,3,0,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step302172 : Forces 13 101 13 [1,4,0,3,0,0,6,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step302173 : Forces 13 101 13 [1,4,12,3,0,0,6,10,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302174 : Forces 13 101 13 [1,4,0,3,12,0,6,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302175 : Forces 13 101 13 [1,4,0,3,0,12,6,10,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step209899 : Forces 13 101 12 [1,4,0,3,0,0,6,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step302172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302173⟩, True.intro⟩, step302174⟩, step302175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133903 : Forces 13 101 11 [1,4,0,3,0,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step209895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209896⟩, True.intro⟩, step209897⟩, step209898⟩, True.intro⟩, True.intro⟩, step209899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209900 : Forces 13 101 12 [1,4,0,3,0,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step209901 : Forces 13 101 12 [1,4,11,3,0,0,6,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302176 : Forces 13 101 13 [1,4,0,3,11,0,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302177 : Forces 13 101 13 [1,4,12,3,11,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302178 : Forces 13 101 13 [1,4,0,3,11,12,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step302179 : Forces 13 101 13 [1,4,0,3,11,0,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step209902 : Forces 13 101 12 [1,4,0,3,11,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step302176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302177⟩, True.intro⟩, True.intro⟩, step302178⟩, True.intro⟩, step302179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209903 : Forces 13 101 12 [1,4,0,3,0,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step209904 : Forces 13 101 12 [1,4,0,3,0,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133904 : Forces 13 101 11 [1,4,0,3,0,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step209900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209901⟩, True.intro⟩, step209902⟩, step209903⟩, True.intro⟩, step209904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74211 : Forces 13 101 10 [1,4,0,3,0,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step133899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133900⟩, True.intro⟩, step133901⟩, step133902⟩, True.intro⟩, step133903⟩, step133904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34766 : Forces 13 101 9 [1,4,0,3,0,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74211
  decide +kernel

theorem step15483 : Forces 13 101 8 [1,4,0,3,0,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34761⟩, True.intro⟩, step34762⟩, step34763⟩, True.intro⟩, step34764⟩, step34765⟩, step34766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15484 : Forces 13 101 8 [1,4,0,3,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step15485 : Forces 13 101 8 [1,4,7,3,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb2c9894154d118a40c51862882942),(171,p 0xcb2c9894134d118a40c51862882942),(251,p 0xcb2c94941344f14a40a51852882942),(164,p 0x6596494a09a278a520528c2944),(178,p 0x1965525282689e2948),(105,p 0x1965525282289a2948),(171,p 0x6595494a08a2314a),(181,p 0x6595494a089e314a),(101,p 0x6594c94a089e314a),(4,p 0x196494a489e314a),(177,p 0x195c94a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step15486 : Forces 13 101 8 [1,4,0,3,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c989415448314418834618830c2),(667,p 0xcb2c98941544831441882c518828c2)] ?_
  decide +kernel

end Pure13L101
