import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46074 : Forces 13 101 9 [3,1,0,0,5,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46075 : Forces 13 101 9 [3,1,8,0,5,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step158756 : Forces 13 101 11 [3,1,0,8,5,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158757 : Forces 13 101 11 [3,1,10,8,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step158758 : Forces 13 101 11 [3,1,0,8,5,10,6,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step242459 : Forces 13 101 12 [3,1,0,8,5,0,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242460 : Forces 13 101 12 [3,1,11,8,5,0,6,10,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step242461 : Forces 13 101 12 [3,1,0,8,5,11,6,10,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step338203 : Forces 13 101 13 [3,1,0,8,5,0,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338204 : Forces 13 101 13 [3,1,12,8,5,0,6,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step338205 : Forces 13 101 13 [3,1,0,8,5,12,6,10,11,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338206 : Forces 13 101 13 [3,1,0,8,5,0,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step242462 : Forces 13 101 12 [3,1,0,8,5,0,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step338203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338204⟩, True.intro⟩, True.intro⟩, step338205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338207 : Forces 13 101 13 [3,1,0,8,5,0,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338208 : Forces 13 101 13 [3,1,12,8,5,0,6,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step338209 : Forces 13 101 13 [3,1,0,8,5,12,6,10,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step429821 : Forces 13 101 15 [3,1,0,8,5,0,6,10,12,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429822 : Forces 13 101 15 [3,1,14,8,5,0,6,10,12,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step429823 : Forces 13 101 15 [3,1,0,8,5,14,6,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step397938 : Forces 13 101 14 [3,1,0,8,5,0,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step429821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429822⟩, True.intro⟩, True.intro⟩, step429823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338210 : Forces 13 101 13 [3,1,0,8,5,0,6,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step397938
  decide +kernel

theorem step242463 : Forces 13 101 12 [3,1,0,8,5,0,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step338207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338208⟩, True.intro⟩, True.intro⟩, step338209⟩, True.intro⟩, True.intro⟩, step338210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158759 : Forces 13 101 11 [3,1,0,8,5,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step242459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242460⟩, True.intro⟩, True.intro⟩, step242461⟩, True.intro⟩, True.intro⟩, step242462⟩, step242463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242464 : Forces 13 101 12 [3,1,0,8,5,0,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242465 : Forces 13 101 12 [3,1,11,8,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step338211 : Forces 13 101 13 [3,1,0,8,5,11,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338212 : Forces 13 101 13 [3,1,12,8,5,11,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338213 : Forces 13 101 13 [3,1,0,8,5,11,6,12,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step338214 : Forces 13 101 13 [3,1,0,8,5,11,6,0,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step242466 : Forces 13 101 12 [3,1,0,8,5,11,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step338211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338213⟩, True.intro⟩, step338214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338215 : Forces 13 101 13 [3,1,0,8,5,0,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338216 : Forces 13 101 13 [3,1,12,8,5,0,6,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step338217 : Forces 13 101 13 [3,1,0,8,5,12,6,11,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step338218 : Forces 13 101 13 [3,1,0,8,5,0,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step242467 : Forces 13 101 12 [3,1,0,8,5,0,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step338215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338216⟩, True.intro⟩, True.intro⟩, step338217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338219 : Forces 13 101 13 [3,1,0,8,5,0,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338220 : Forces 13 101 13 [3,1,12,8,5,0,6,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step338221 : Forces 13 101 13 [3,1,0,8,5,12,6,0,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step338222 : Forces 13 101 13 [3,1,0,8,5,0,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242468 : Forces 13 101 12 [3,1,0,8,5,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step338219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338220⟩, True.intro⟩, True.intro⟩, step338221⟩, True.intro⟩, step338222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158760 : Forces 13 101 11 [3,1,0,8,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step242464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242465⟩, True.intro⟩, True.intro⟩, step242466⟩, True.intro⟩, step242467⟩, True.intro⟩, step242468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242469 : Forces 13 101 12 [3,1,0,8,5,0,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242470 : Forces 13 101 12 [3,1,11,8,5,0,6,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step242471 : Forces 13 101 12 [3,1,0,8,5,11,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step242472 : Forces 13 101 12 [3,1,0,8,5,0,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step338223 : Forces 13 101 13 [3,1,0,8,5,0,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338224 : Forces 13 101 13 [3,1,12,8,5,0,6,0,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step338225 : Forces 13 101 13 [3,1,0,8,5,12,6,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step429824 : Forces 13 101 15 [3,1,0,8,5,0,6,12,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429825 : Forces 13 101 15 [3,1,14,8,5,0,6,12,11,10,7,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step429826 : Forces 13 101 15 [3,1,0,8,5,14,6,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step397939 : Forces 13 101 14 [3,1,0,8,5,0,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step429824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429825⟩, True.intro⟩, True.intro⟩, step429826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338226 : Forces 13 101 13 [3,1,0,8,5,0,6,12,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step397939
  decide +kernel

theorem step242473 : Forces 13 101 12 [3,1,0,8,5,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step338223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338224⟩, True.intro⟩, True.intro⟩, step338225⟩, True.intro⟩, step338226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158761 : Forces 13 101 11 [3,1,0,8,5,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step242469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242470⟩, True.intro⟩, True.intro⟩, step242471⟩, True.intro⟩, step242472⟩, step242473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94515 : Forces 13 101 10 [3,1,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step158756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158757⟩, True.intro⟩, True.intro⟩, step158758⟩, True.intro⟩, step158759⟩, step158760⟩, step158761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46076 : Forces 13 101 9 [3,1,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94515
  decide +kernel

theorem step158762 : Forces 13 101 11 [3,1,0,0,5,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step158763 : Forces 13 101 11 [3,1,10,0,5,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step158764 : Forces 13 101 11 [3,1,0,10,5,8,6,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step242474 : Forces 13 101 12 [3,1,0,0,5,8,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242475 : Forces 13 101 12 [3,1,11,0,5,8,6,10,0,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step242476 : Forces 13 101 12 [3,1,0,11,5,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step338227 : Forces 13 101 13 [3,1,0,0,5,8,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338228 : Forces 13 101 13 [3,1,12,0,5,8,6,10,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338229 : Forces 13 101 13 [3,1,0,12,5,8,6,10,11,0,7,2] [] Required := by
  refine priced 10001 [(96,p 0x326292314818a38c518528a3c718838c2),(385,p 0x19314918a40a51c528c3c718830c2),(1057,p 0x3252921c318818c2)] ?_
  decide +kernel

theorem step338230 : Forces 13 101 13 [3,1,0,0,5,8,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step242477 : Forces 13 101 12 [3,1,0,0,5,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step338227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338228⟩, step338229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242478 : Forces 13 101 12 [3,1,0,0,5,8,6,10,0,11,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step158765 : Forces 13 101 11 [3,1,0,0,5,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step242474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242475⟩, step242476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242477⟩, step242478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242479 : Forces 13 101 12 [3,1,0,0,5,8,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242480 : Forces 13 101 12 [3,1,11,0,5,8,6,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x62944c841c2908),(1,p 0x14a5084202908)] ?_
  decide +kernel

theorem step338231 : Forces 13 101 13 [3,1,0,11,5,8,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338232 : Forces 13 101 13 [3,1,12,11,5,8,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step338233 : Forces 13 101 13 [3,1,0,11,5,8,6,12,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338234 : Forces 13 101 13 [3,1,0,11,5,8,6,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step242481 : Forces 13 101 12 [3,1,0,11,5,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step338231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338233⟩, True.intro⟩, step338234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338235 : Forces 13 101 13 [3,1,0,0,5,8,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338236 : Forces 13 101 13 [3,1,12,0,5,8,6,11,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step338237 : Forces 13 101 13 [3,1,0,12,5,8,6,11,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step338238 : Forces 13 101 13 [3,1,0,0,5,8,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step242482 : Forces 13 101 12 [3,1,0,0,5,8,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step338235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338236⟩, step338237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338239 : Forces 13 101 13 [3,1,0,0,5,8,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step338240 : Forces 13 101 13 [3,1,12,0,5,8,6,0,10,11,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step443490 : Forces 13 101 16 [3,1,0,12,5,8,6,0,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step443491 : Forces 13 101 16 [3,1,15,12,5,8,6,0,10,11,7,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step443492 : Forces 13 101 16 [3,1,0,12,5,8,6,15,10,11,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step429827 : Forces 13 101 15 [3,1,0,12,5,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step443490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397940 : Forces 13 101 14 [3,1,0,12,5,8,6,0,10,11,7,2] [] Required := by
  refine advance 5 7 ?_ step429827
  decide +kernel

theorem step338241 : Forces 13 101 13 [3,1,0,12,5,8,6,0,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step397940
  decide +kernel

theorem step338242 : Forces 13 101 13 [3,1,0,0,5,8,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242483 : Forces 13 101 12 [3,1,0,0,5,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step338239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338240⟩, step338241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158766 : Forces 13 101 11 [3,1,0,0,5,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step242479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242480⟩, step242481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242482⟩, True.intro⟩, step242483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158767 : Forces 13 101 11 [3,1,0,0,5,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step94516 : Forces 13 101 10 [3,1,0,0,5,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step158762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158763⟩, step158764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158765⟩, step158766⟩, step158767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46077 : Forces 13 101 9 [3,1,0,0,5,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94516
  decide +kernel

theorem step158768 : Forces 13 101 11 [3,1,0,0,5,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158769 : Forces 13 101 11 [3,1,10,0,5,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step242484 : Forces 13 101 12 [3,1,0,10,5,0,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242485 : Forces 13 101 12 [3,1,11,10,5,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338243 : Forces 13 101 13 [3,1,0,10,5,11,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338244 : Forces 13 101 13 [3,1,12,10,5,11,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step338245 : Forces 13 101 13 [3,1,0,10,5,11,6,8,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step397941 : Forces 13 101 14 [3,1,0,10,5,11,6,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397942 : Forces 13 101 14 [3,1,13,10,5,11,6,8,0,12,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397943 : Forces 13 101 14 [3,1,0,10,5,11,6,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338246 : Forces 13 101 13 [3,1,0,10,5,11,6,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step397941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242486 : Forces 13 101 12 [3,1,0,10,5,11,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step338243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338245⟩, step338246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338247 : Forces 13 101 13 [3,1,0,10,5,0,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338248 : Forces 13 101 13 [3,1,12,10,5,0,6,8,11,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step338249 : Forces 13 101 13 [3,1,0,10,5,12,6,8,11,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338250 : Forces 13 101 13 [3,1,0,10,5,0,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step242487 : Forces 13 101 12 [3,1,0,10,5,0,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step338247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338248⟩, True.intro⟩, True.intro⟩, step338249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338251 : Forces 13 101 13 [3,1,0,10,5,0,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338252 : Forces 13 101 13 [3,1,12,10,5,0,6,8,0,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x6494a04a4e4473143188)] ?_
  decide +kernel

theorem step338253 : Forces 13 101 13 [3,1,0,10,5,12,6,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step338254 : Forces 13 101 13 [3,1,0,10,5,0,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242488 : Forces 13 101 12 [3,1,0,10,5,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step338251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338252⟩, True.intro⟩, True.intro⟩, step338253⟩, True.intro⟩, True.intro⟩, step338254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158770 : Forces 13 101 11 [3,1,0,10,5,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step242484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242485⟩, True.intro⟩, True.intro⟩, step242486⟩, True.intro⟩, True.intro⟩, step242487⟩, step242488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242489 : Forces 13 101 12 [3,1,0,0,5,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242490 : Forces 13 101 12 [3,1,11,0,5,10,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step242491 : Forces 13 101 12 [3,1,0,11,5,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step338255 : Forces 13 101 13 [3,1,0,0,5,10,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338256 : Forces 13 101 13 [3,1,12,0,5,10,6,8,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step338257 : Forces 13 101 13 [3,1,0,12,5,10,6,8,11,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step338258 : Forces 13 101 13 [3,1,0,0,5,10,6,8,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step242492 : Forces 13 101 12 [3,1,0,0,5,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step338255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338256⟩, step338257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338259 : Forces 13 101 13 [3,1,0,0,5,10,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338260 : Forces 13 101 13 [3,1,12,0,5,10,6,8,0,11,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397944 : Forces 13 101 14 [3,1,0,12,5,10,6,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397945 : Forces 13 101 14 [3,1,13,12,5,10,6,8,0,11,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397946 : Forces 13 101 14 [3,1,0,12,5,10,6,8,13,11,7,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step338261 : Forces 13 101 13 [3,1,0,12,5,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step397944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338262 : Forces 13 101 13 [3,1,0,0,5,10,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242493 : Forces 13 101 12 [3,1,0,0,5,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step338259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338260⟩, step338261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158771 : Forces 13 101 11 [3,1,0,0,5,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step242489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242490⟩, step242491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242492⟩, step242493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242494 : Forces 13 101 12 [3,1,0,0,5,0,6,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397947 : Forces 13 101 14 [3,1,11,0,5,0,6,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397948 : Forces 13 101 14 [3,1,11,13,5,0,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step397949 : Forces 13 101 14 [3,1,11,0,5,13,6,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step448959 : Forces 13 101 17 [3,1,11,0,5,0,6,8,10,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448960 : Forces 13 101 17 [3,1,11,16,5,0,6,8,10,13,7,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step448961 : Forces 13 101 17 [3,1,11,0,5,16,6,8,10,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step443493 : Forces 13 101 16 [3,1,11,0,5,0,6,8,10,13,7,2] [] Required := by
  refine splitGap ?_ step448959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448960⟩, True.intro⟩, step448961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429828 : Forces 13 101 15 [3,1,11,0,5,0,6,8,10,13,7,2] [] Required := by
  refine advance 0 3 ?_ step443493
  decide +kernel

theorem step397950 : Forces 13 101 14 [3,1,11,0,5,0,6,8,10,13,7,2] [] Required := by
  refine advance 6 8 ?_ step429828
  decide +kernel

theorem step338263 : Forces 13 101 13 [3,1,11,0,5,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step397947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397948⟩, True.intro⟩, step397949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242495 : Forces 13 101 12 [3,1,11,0,5,0,6,8,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step338263
  decide +kernel

theorem step338264 : Forces 13 101 13 [3,1,0,11,5,0,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338265 : Forces 13 101 13 [3,1,12,11,5,0,6,8,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step338266 : Forces 13 101 13 [3,1,0,11,5,12,6,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step338267 : Forces 13 101 13 [3,1,0,11,5,0,6,8,10,12,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step242496 : Forces 13 101 12 [3,1,0,11,5,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step338264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338265⟩, True.intro⟩, True.intro⟩, step338266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338268 : Forces 13 101 13 [3,1,0,0,5,11,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338269 : Forces 13 101 13 [3,1,12,0,5,11,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338270 : Forces 13 101 13 [3,1,0,12,5,11,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step338271 : Forces 13 101 13 [3,1,0,0,5,11,6,8,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step242497 : Forces 13 101 12 [3,1,0,0,5,11,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step338268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338269⟩, step338270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242498 : Forces 13 101 12 [3,1,0,0,5,0,6,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158772 : Forces 13 101 11 [3,1,0,0,5,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step242494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242495⟩, step242496⟩, True.intro⟩, step242497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242499 : Forces 13 101 12 [3,1,0,0,5,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step397951 : Forces 13 101 14 [3,1,11,0,5,0,6,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step397952 : Forces 13 101 14 [3,1,11,13,5,0,6,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step397953 : Forces 13 101 14 [3,1,11,0,5,13,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step448962 : Forces 13 101 17 [3,1,11,0,5,0,6,8,13,10,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448963 : Forces 13 101 17 [3,1,11,16,5,0,6,8,13,10,7,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step448964 : Forces 13 101 17 [3,1,11,0,5,16,6,8,13,10,7,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step443494 : Forces 13 101 16 [3,1,11,0,5,0,6,8,13,10,7,2] [] Required := by
  refine splitGap ?_ step448962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448963⟩, True.intro⟩, step448964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429829 : Forces 13 101 15 [3,1,11,0,5,0,6,8,13,10,7,2] [] Required := by
  refine advance 0 3 ?_ step443494
  decide +kernel

theorem step397954 : Forces 13 101 14 [3,1,11,0,5,0,6,8,13,10,7,2] [] Required := by
  refine advance 6 8 ?_ step429829
  decide +kernel

theorem step338272 : Forces 13 101 13 [3,1,11,0,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step397951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397952⟩, True.intro⟩, step397953⟩, True.intro⟩, True.intro⟩, step397954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242500 : Forces 13 101 12 [3,1,11,0,5,0,6,8,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step338272
  decide +kernel

theorem step338273 : Forces 13 101 13 [3,1,0,11,5,0,6,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338274 : Forces 13 101 13 [3,1,12,11,5,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step338275 : Forces 13 101 13 [3,1,0,11,5,12,6,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338276 : Forces 13 101 13 [3,1,0,11,5,0,6,8,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step242501 : Forces 13 101 12 [3,1,0,11,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step338273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338274⟩, True.intro⟩, True.intro⟩, step338275⟩, True.intro⟩, True.intro⟩, step338276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242502 : Forces 13 101 12 [3,1,0,0,5,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step242503 : Forces 13 101 12 [3,1,0,0,5,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158773 : Forces 13 101 11 [3,1,0,0,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step242499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242500⟩, step242501⟩, True.intro⟩, step242502⟩, True.intro⟩, True.intro⟩, step242503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94517 : Forces 13 101 10 [3,1,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step158768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158769⟩, step158770⟩, True.intro⟩, step158771⟩, True.intro⟩, True.intro⟩, step158772⟩, step158773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46078 : Forces 13 101 9 [3,1,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94517
  decide +kernel

theorem step158774 : Forces 13 101 11 [3,1,0,0,5,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step338277 : Forces 13 101 13 [3,1,10,0,5,0,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step338278 : Forces 13 101 13 [3,1,10,12,5,0,6,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step397955 : Forces 13 101 14 [3,1,10,0,5,12,6,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397956 : Forces 13 101 14 [3,1,10,13,5,12,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step443495 : Forces 13 101 16 [3,1,10,0,5,12,6,13,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443496 : Forces 13 101 16 [3,1,10,15,5,12,6,13,8,0,7,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step443497 : Forces 13 101 16 [3,1,10,0,5,12,6,13,8,15,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step429830 : Forces 13 101 15 [3,1,10,0,5,12,6,13,8,0,7,2] [] Required := by
  refine splitGap ?_ step443495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397957 : Forces 13 101 14 [3,1,10,0,5,12,6,13,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step429830
  decide +kernel

theorem step443498 : Forces 13 101 16 [3,1,10,0,5,12,6,0,8,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step443499 : Forces 13 101 16 [3,1,10,15,5,12,6,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step443500 : Forces 13 101 16 [3,1,10,0,5,12,6,15,8,13,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step429831 : Forces 13 101 15 [3,1,10,0,5,12,6,0,8,13,7,2] [] Required := by
  refine splitGap ?_ step443498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397958 : Forces 13 101 14 [3,1,10,0,5,12,6,0,8,13,7,2] [] Required := by
  refine advance 0 3 ?_ step429831
  decide +kernel

theorem step338279 : Forces 13 101 13 [3,1,10,0,5,12,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step397955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397957⟩, True.intro⟩, step397958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397959 : Forces 13 101 14 [3,1,10,0,5,0,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397960 : Forces 13 101 14 [3,1,10,13,5,0,6,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step397961 : Forces 13 101 14 [3,1,10,0,5,13,6,12,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step397962 : Forces 13 101 14 [3,1,10,0,5,0,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step338280 : Forces 13 101 13 [3,1,10,0,5,0,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step397959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397960⟩, True.intro⟩, step397961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397963 : Forces 13 101 14 [3,1,10,0,5,0,6,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step397964 : Forces 13 101 14 [3,1,10,13,5,0,6,0,8,12,7,2] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step397965 : Forces 13 101 14 [3,1,10,0,5,13,6,0,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step397966 : Forces 13 101 14 [3,1,10,0,5,0,6,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338281 : Forces 13 101 13 [3,1,10,0,5,0,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step397963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397964⟩, True.intro⟩, step397965⟩, True.intro⟩, step397966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242504 : Forces 13 101 12 [3,1,10,0,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step338277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338278⟩, True.intro⟩, step338279⟩, True.intro⟩, step338280⟩, True.intro⟩, step338281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158775 : Forces 13 101 11 [3,1,10,0,5,0,6,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step242504
  decide +kernel

theorem step242505 : Forces 13 101 12 [3,1,0,10,5,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242506 : Forces 13 101 12 [3,1,11,10,5,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338282 : Forces 13 101 13 [3,1,0,10,5,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338283 : Forces 13 101 13 [3,1,12,10,5,11,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step338284 : Forces 13 101 13 [3,1,0,10,5,11,6,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step397967 : Forces 13 101 14 [3,1,0,10,5,11,6,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397968 : Forces 13 101 14 [3,1,13,10,5,11,6,0,8,12,7,2] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step397969 : Forces 13 101 14 [3,1,0,10,5,11,6,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338285 : Forces 13 101 13 [3,1,0,10,5,11,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step397967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242507 : Forces 13 101 12 [3,1,0,10,5,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step338282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338284⟩, True.intro⟩, step338285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338286 : Forces 13 101 13 [3,1,0,10,5,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338287 : Forces 13 101 13 [3,1,12,10,5,0,6,11,8,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step338288 : Forces 13 101 13 [3,1,0,10,5,12,6,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step338289 : Forces 13 101 13 [3,1,0,10,5,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step242508 : Forces 13 101 12 [3,1,0,10,5,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step338286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338287⟩, True.intro⟩, True.intro⟩, step338288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338290 : Forces 13 101 13 [3,1,0,10,5,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338291 : Forces 13 101 13 [3,1,12,10,5,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step338292 : Forces 13 101 13 [3,1,0,10,5,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step338293 : Forces 13 101 13 [3,1,0,10,5,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242509 : Forces 13 101 12 [3,1,0,10,5,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step338290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338291⟩, True.intro⟩, True.intro⟩, step338292⟩, True.intro⟩, step338293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158776 : Forces 13 101 11 [3,1,0,10,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step242505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242506⟩, True.intro⟩, True.intro⟩, step242507⟩, True.intro⟩, step242508⟩, True.intro⟩, step242509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242510 : Forces 13 101 12 [3,1,0,0,5,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242511 : Forces 13 101 12 [3,1,11,0,5,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step242512 : Forces 13 101 12 [3,1,0,11,5,10,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step338294 : Forces 13 101 13 [3,1,0,0,5,10,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338295 : Forces 13 101 13 [3,1,12,0,5,10,6,11,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step338296 : Forces 13 101 13 [3,1,0,12,5,10,6,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step338297 : Forces 13 101 13 [3,1,0,0,5,10,6,11,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step242513 : Forces 13 101 12 [3,1,0,0,5,10,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step338294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338295⟩, step338296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338298 : Forces 13 101 13 [3,1,0,0,5,10,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step338299 : Forces 13 101 13 [3,1,12,0,5,10,6,0,8,11,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397970 : Forces 13 101 14 [3,1,0,12,5,10,6,0,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397971 : Forces 13 101 14 [3,1,13,12,5,10,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step397972 : Forces 13 101 14 [3,1,0,12,5,10,6,13,8,11,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step338300 : Forces 13 101 13 [3,1,0,12,5,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step397970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338301 : Forces 13 101 13 [3,1,0,0,5,10,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242514 : Forces 13 101 12 [3,1,0,0,5,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step338298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338299⟩, step338300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158777 : Forces 13 101 11 [3,1,0,0,5,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step242510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242511⟩, step242512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242513⟩, True.intro⟩, step242514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242515 : Forces 13 101 12 [3,1,0,0,5,0,6,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397973 : Forces 13 101 14 [3,1,11,0,5,0,6,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397974 : Forces 13 101 14 [3,1,11,13,5,0,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step397975 : Forces 13 101 14 [3,1,11,0,5,13,6,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step429832 : Forces 13 101 15 [3,1,11,0,5,0,6,10,8,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step429833 : Forces 13 101 15 [3,1,11,14,5,0,6,10,8,13,7,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step429834 : Forces 13 101 15 [3,1,11,0,5,14,6,10,8,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step397976 : Forces 13 101 14 [3,1,11,0,5,0,6,10,8,13,7,2] [] Required := by
  refine splitGap ?_ step429832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429833⟩, True.intro⟩, step429834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338302 : Forces 13 101 13 [3,1,11,0,5,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step397973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397974⟩, True.intro⟩, step397975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242516 : Forces 13 101 12 [3,1,11,0,5,0,6,10,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step338302
  decide +kernel

theorem step242517 : Forces 13 101 12 [3,1,0,11,5,0,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step242518 : Forces 13 101 12 [3,1,0,0,5,11,6,10,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step242519 : Forces 13 101 12 [3,1,0,0,5,0,6,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158778 : Forces 13 101 11 [3,1,0,0,5,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step242515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242516⟩, step242517⟩, True.intro⟩, step242518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242520 : Forces 13 101 12 [3,1,0,0,5,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step397977 : Forces 13 101 14 [3,1,11,0,5,0,6,0,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step397978 : Forces 13 101 14 [3,1,11,13,5,0,6,0,8,10,7,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step397979 : Forces 13 101 14 [3,1,11,0,5,13,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step397980 : Forces 13 101 14 [3,1,11,0,5,0,6,13,8,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338303 : Forces 13 101 13 [3,1,11,0,5,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step397977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397978⟩, True.intro⟩, step397979⟩, True.intro⟩, step397980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242521 : Forces 13 101 12 [3,1,11,0,5,0,6,0,8,10,7,2] [] Required := by
  refine advance 1 3 ?_ step338303
  decide +kernel

theorem step338304 : Forces 13 101 13 [3,1,0,11,5,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338305 : Forces 13 101 13 [3,1,12,11,5,0,6,0,8,10,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step338306 : Forces 13 101 13 [3,1,0,11,5,12,6,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338307 : Forces 13 101 13 [3,1,0,11,5,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242522 : Forces 13 101 12 [3,1,0,11,5,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step338304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338305⟩, True.intro⟩, True.intro⟩, step338306⟩, True.intro⟩, step338307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242523 : Forces 13 101 12 [3,1,0,0,5,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step242524 : Forces 13 101 12 [3,1,0,0,5,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158779 : Forces 13 101 11 [3,1,0,0,5,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step242520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242521⟩, step242522⟩, True.intro⟩, step242523⟩, True.intro⟩, step242524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94518 : Forces 13 101 10 [3,1,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step158774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158775⟩, step158776⟩, True.intro⟩, step158777⟩, True.intro⟩, step158778⟩, True.intro⟩, step158779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46079 : Forces 13 101 9 [3,1,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94518
  decide +kernel

theorem step158780 : Forces 13 101 11 [3,1,0,0,5,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158781 : Forces 13 101 11 [3,1,10,0,5,0,6,0,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step158782 : Forces 13 101 11 [3,1,0,10,5,0,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158783 : Forces 13 101 11 [3,1,0,0,5,10,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step242525 : Forces 13 101 12 [3,1,0,0,5,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step242526 : Forces 13 101 12 [3,1,11,0,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step242527 : Forces 13 101 12 [3,1,0,11,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step242528 : Forces 13 101 12 [3,1,0,0,5,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step338308 : Forces 13 101 13 [3,1,0,0,5,0,6,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step338309 : Forces 13 101 13 [3,1,12,0,5,0,6,10,11,8,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338310 : Forces 13 101 13 [3,1,0,12,5,0,6,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338311 : Forces 13 101 13 [3,1,0,0,5,12,6,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step242529 : Forces 13 101 12 [3,1,0,0,5,0,6,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step338308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338309⟩, step338310⟩, True.intro⟩, step338311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158784 : Forces 13 101 11 [3,1,0,0,5,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step242525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242526⟩, step242527⟩, True.intro⟩, step242528⟩, True.intro⟩, True.intro⟩, step242529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242530 : Forces 13 101 12 [3,1,0,0,5,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242531 : Forces 13 101 12 [3,1,11,0,5,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step338312 : Forces 13 101 13 [3,1,0,11,5,0,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338313 : Forces 13 101 13 [3,1,12,11,5,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step338314 : Forces 13 101 13 [3,1,0,11,5,12,6,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step338315 : Forces 13 101 13 [3,1,0,11,5,0,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242532 : Forces 13 101 12 [3,1,0,11,5,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step338312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338313⟩, True.intro⟩, True.intro⟩, step338314⟩, True.intro⟩, step338315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242533 : Forces 13 101 12 [3,1,0,0,5,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step242534 : Forces 13 101 12 [3,1,0,0,5,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158785 : Forces 13 101 11 [3,1,0,0,5,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step242530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242531⟩, step242532⟩, True.intro⟩, step242533⟩, True.intro⟩, step242534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94519 : Forces 13 101 10 [3,1,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step158780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158781⟩, step158782⟩, True.intro⟩, step158783⟩, True.intro⟩, step158784⟩, step158785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46080 : Forces 13 101 9 [3,1,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94519
  decide +kernel

theorem step20258 : Forces 13 101 8 [3,1,0,0,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46075⟩, step46076⟩, True.intro⟩, step46077⟩, True.intro⟩, step46078⟩, step46079⟩, step46080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20259 : Forces 13 101 8 [3,1,0,0,5,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20260 : Forces 13 101 8 [3,1,7,0,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c9694154c831468a41852082902),(494,p 0xcb2c96941344831468a41852082902),(494,p 0xcb2c94941344831468a41852082902),(617,p 0x195494a489a318a),(124,p 0x195494a479a318a),(617,p 0x65525291e318c)] ?_
  decide +kernel

theorem step20261 : Forces 13 101 8 [3,1,0,7,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

end Pure13L101
