import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23362 : Forces 13 101 9 [1,2,0,0,5,0,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23363 : Forces 13 101 9 [1,2,8,0,5,0,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52206 : Forces 13 101 10 [1,2,0,8,5,0,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52207 : Forces 13 101 10 [1,2,9,8,5,0,7,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step52208 : Forces 13 101 10 [1,2,0,8,5,9,7,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step169023 : Forces 13 101 12 [1,2,0,8,5,0,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169024 : Forces 13 101 12 [1,2,11,8,5,0,7,9,0,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step169025 : Forces 13 101 12 [1,2,0,8,5,11,7,9,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169026 : Forces 13 101 12 [1,2,0,8,5,0,7,9,11,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48b520528e4c831441882c518828c2),(555,p 0xc98a48b520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step256509 : Forces 13 101 13 [1,2,0,8,5,0,7,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256510 : Forces 13 101 13 [1,2,12,8,5,0,7,9,0,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step256511 : Forces 13 101 13 [1,2,0,8,5,12,7,9,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256512 : Forces 13 101 13 [1,2,0,8,5,0,7,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169027 : Forces 13 101 12 [1,2,0,8,5,0,7,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step256509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256510⟩, True.intro⟩, True.intro⟩, step256511⟩, True.intro⟩, True.intro⟩, step256512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103206 : Forces 13 101 11 [1,2,0,8,5,0,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169024⟩, True.intro⟩, True.intro⟩, step169025⟩, True.intro⟩, True.intro⟩, step169026⟩, step169027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52209 : Forces 13 101 10 [1,2,0,8,5,0,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103206
  decide +kernel

theorem step169028 : Forces 13 101 12 [1,2,0,8,5,0,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169029 : Forces 13 101 12 [1,2,11,8,5,0,7,0,9,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step256513 : Forces 13 101 13 [1,2,0,8,5,11,7,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256514 : Forces 13 101 13 [1,2,12,8,5,11,7,0,9,0,6,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step256515 : Forces 13 101 13 [1,2,0,8,5,11,7,12,9,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step256516 : Forces 13 101 13 [1,2,0,8,5,11,7,0,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step169030 : Forces 13 101 12 [1,2,0,8,5,11,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256515⟩, True.intro⟩, step256516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169031 : Forces 13 101 12 [1,2,0,8,5,0,7,11,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256517 : Forces 13 101 13 [1,2,0,8,5,0,7,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256518 : Forces 13 101 13 [1,2,12,8,5,0,7,0,9,11,6,4] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step256519 : Forces 13 101 13 [1,2,0,8,5,12,7,0,9,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256520 : Forces 13 101 13 [1,2,0,8,5,0,7,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169032 : Forces 13 101 12 [1,2,0,8,5,0,7,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step256517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256518⟩, True.intro⟩, True.intro⟩, step256519⟩, True.intro⟩, step256520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103207 : Forces 13 101 11 [1,2,0,8,5,0,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169029⟩, True.intro⟩, True.intro⟩, step169030⟩, True.intro⟩, step169031⟩, True.intro⟩, step169032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52210 : Forces 13 101 10 [1,2,0,8,5,0,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103207
  decide +kernel

theorem step169033 : Forces 13 101 12 [1,2,0,8,5,0,7,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169034 : Forces 13 101 12 [1,2,11,8,5,0,7,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step256521 : Forces 13 101 13 [1,2,0,8,5,11,7,0,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256522 : Forces 13 101 13 [1,2,12,8,5,11,7,0,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256523 : Forces 13 101 13 [1,2,0,8,5,11,7,12,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step256524 : Forces 13 101 13 [1,2,0,8,5,11,7,0,12,9,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step169035 : Forces 13 101 12 [1,2,0,8,5,11,7,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step256521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256523⟩, step256524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256525 : Forces 13 101 13 [1,2,0,8,5,0,7,11,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256526 : Forces 13 101 13 [1,2,12,8,5,0,7,11,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256527 : Forces 13 101 13 [1,2,0,8,5,12,7,11,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step404559 : Forces 13 101 15 [1,2,0,8,5,0,7,11,12,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step404560 : Forces 13 101 15 [1,2,14,8,5,0,7,11,12,9,6,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step404561 : Forces 13 101 15 [1,2,0,8,5,14,7,11,12,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step350393 : Forces 13 101 14 [1,2,0,8,5,0,7,11,12,9,6,4] [] Required := by
  refine splitGap ?_ step404559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404560⟩, True.intro⟩, True.intro⟩, step404561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256528 : Forces 13 101 13 [1,2,0,8,5,0,7,11,12,9,6,4] [] Required := by
  refine advance 3 5 ?_ step350393
  decide +kernel

theorem step169036 : Forces 13 101 12 [1,2,0,8,5,0,7,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step256525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256526⟩, True.intro⟩, True.intro⟩, step256527⟩, True.intro⟩, True.intro⟩, step256528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256529 : Forces 13 101 13 [1,2,0,8,5,0,7,0,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256530 : Forces 13 101 13 [1,2,12,8,5,0,7,0,11,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256531 : Forces 13 101 13 [1,2,0,8,5,12,7,0,11,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step256532 : Forces 13 101 13 [1,2,0,8,5,0,7,12,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169037 : Forces 13 101 12 [1,2,0,8,5,0,7,0,11,9,6,4] [] Required := by
  refine splitGap ?_ step256529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256530⟩, True.intro⟩, True.intro⟩, step256531⟩, True.intro⟩, step256532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103208 : Forces 13 101 11 [1,2,0,8,5,0,7,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step169033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169034⟩, True.intro⟩, True.intro⟩, step169035⟩, True.intro⟩, step169036⟩, step169037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52211 : Forces 13 101 10 [1,2,0,8,5,0,7,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103208
  decide +kernel

theorem step23364 : Forces 13 101 9 [1,2,0,8,5,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52207⟩, True.intro⟩, True.intro⟩, step52208⟩, True.intro⟩, step52209⟩, step52210⟩, step52211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52212 : Forces 13 101 10 [1,2,0,0,5,8,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step52213 : Forces 13 101 10 [1,2,9,0,5,8,7,0,0,0,6,4] [] Required := by
  refine priced 4 [(1,p 0x6534c841c2908),(1,p 0x154c84202908)] ?_
  decide +kernel

theorem step52214 : Forces 13 101 10 [1,2,0,9,5,8,7,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step169038 : Forces 13 101 12 [1,2,0,0,5,8,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169039 : Forces 13 101 12 [1,2,11,0,5,8,7,9,0,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step169040 : Forces 13 101 12 [1,2,0,11,5,8,7,9,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169041 : Forces 13 101 12 [1,2,0,0,5,8,7,9,11,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step169042 : Forces 13 101 12 [1,2,0,0,5,8,7,9,0,11,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step103209 : Forces 13 101 11 [1,2,0,0,5,8,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169039⟩, step169040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169041⟩, step169042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52215 : Forces 13 101 10 [1,2,0,0,5,8,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103209
  decide +kernel

theorem step169043 : Forces 13 101 12 [1,2,0,0,5,8,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169044 : Forces 13 101 12 [1,2,11,0,5,8,7,0,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step256533 : Forces 13 101 13 [1,2,0,11,5,8,7,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256534 : Forces 13 101 13 [1,2,12,11,5,8,7,0,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256535 : Forces 13 101 13 [1,2,0,11,5,8,7,12,9,0,6,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step256536 : Forces 13 101 13 [1,2,0,11,5,8,7,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step169045 : Forces 13 101 12 [1,2,0,11,5,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256535⟩, True.intro⟩, step256536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169046 : Forces 13 101 12 [1,2,0,0,5,8,7,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step169047 : Forces 13 101 12 [1,2,0,0,5,8,7,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step103210 : Forces 13 101 11 [1,2,0,0,5,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169044⟩, step169045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169046⟩, True.intro⟩, step169047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52216 : Forces 13 101 10 [1,2,0,0,5,8,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103210
  decide +kernel

theorem step52217 : Forces 13 101 10 [1,2,0,0,5,8,7,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step23365 : Forces 13 101 9 [1,2,0,0,5,8,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52213⟩, step52214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52215⟩, step52216⟩, step52217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52218 : Forces 13 101 10 [1,2,0,0,5,0,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step52219 : Forces 13 101 10 [1,2,9,0,5,0,7,8,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step169048 : Forces 13 101 12 [1,2,0,9,5,0,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169049 : Forces 13 101 12 [1,2,11,9,5,0,7,8,0,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256537 : Forces 13 101 13 [1,2,0,9,5,11,7,8,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256538 : Forces 13 101 13 [1,2,12,9,5,11,7,8,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256539 : Forces 13 101 13 [1,2,0,9,5,11,7,8,12,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256540 : Forces 13 101 13 [1,2,0,9,5,11,7,8,0,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step169050 : Forces 13 101 12 [1,2,0,9,5,11,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step256537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256539⟩, step256540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169051 : Forces 13 101 12 [1,2,0,9,5,0,7,8,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256541 : Forces 13 101 13 [1,2,0,9,5,0,7,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256542 : Forces 13 101 13 [1,2,12,9,5,0,7,8,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256543 : Forces 13 101 13 [1,2,0,9,5,12,7,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256544 : Forces 13 101 13 [1,2,0,9,5,0,7,8,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169052 : Forces 13 101 12 [1,2,0,9,5,0,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step256541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256542⟩, True.intro⟩, True.intro⟩, step256543⟩, True.intro⟩, True.intro⟩, step256544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103211 : Forces 13 101 11 [1,2,0,9,5,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169049⟩, True.intro⟩, True.intro⟩, step169050⟩, True.intro⟩, True.intro⟩, step169051⟩, step169052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52220 : Forces 13 101 10 [1,2,0,9,5,0,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103211
  decide +kernel

theorem step169053 : Forces 13 101 12 [1,2,0,0,5,9,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169054 : Forces 13 101 12 [1,2,11,0,5,9,7,8,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step169055 : Forces 13 101 12 [1,2,0,11,5,9,7,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256545 : Forces 13 101 13 [1,2,0,0,5,9,7,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256546 : Forces 13 101 13 [1,2,12,0,5,9,7,8,11,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256547 : Forces 13 101 13 [1,2,0,12,5,9,7,8,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256548 : Forces 13 101 13 [1,2,0,0,5,9,7,8,11,12,6,4] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step169056 : Forces 13 101 12 [1,2,0,0,5,9,7,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step256545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256546⟩, step256547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169057 : Forces 13 101 12 [1,2,0,0,5,9,7,8,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103212 : Forces 13 101 11 [1,2,0,0,5,9,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169054⟩, step169055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169056⟩, step169057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52221 : Forces 13 101 10 [1,2,0,0,5,9,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103212
  decide +kernel

theorem step169058 : Forces 13 101 12 [1,2,0,0,5,0,7,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step256549 : Forces 13 101 13 [1,2,11,0,5,0,7,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step256550 : Forces 13 101 13 [1,2,11,12,5,0,7,8,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256551 : Forces 13 101 13 [1,2,11,0,5,12,7,8,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step256552 : Forces 13 101 13 [1,2,11,0,5,0,7,8,9,12,6,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step169059 : Forces 13 101 12 [1,2,11,0,5,0,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step256550⟩, True.intro⟩, step256551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169060 : Forces 13 101 12 [1,2,0,11,5,0,7,8,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256553 : Forces 13 101 13 [1,2,0,0,5,11,7,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256554 : Forces 13 101 13 [1,2,12,0,5,11,7,8,9,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256555 : Forces 13 101 13 [1,2,0,12,5,11,7,8,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256556 : Forces 13 101 13 [1,2,0,0,5,11,7,8,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step169061 : Forces 13 101 12 [1,2,0,0,5,11,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256554⟩, step256555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169062 : Forces 13 101 12 [1,2,0,0,5,0,7,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103213 : Forces 13 101 11 [1,2,0,0,5,0,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step169058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169059⟩, step169060⟩, True.intro⟩, step169061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52222 : Forces 13 101 10 [1,2,0,0,5,0,7,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103213
  decide +kernel

theorem step52223 : Forces 13 101 10 [1,2,0,0,5,0,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23366 : Forces 13 101 9 [1,2,0,0,5,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step52218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52219⟩, step52220⟩, True.intro⟩, step52221⟩, True.intro⟩, True.intro⟩, step52222⟩, step52223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52224 : Forces 13 101 10 [1,2,0,0,5,0,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step350394 : Forces 13 101 14 [1,2,9,0,5,0,7,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step350395 : Forces 13 101 14 [1,2,9,13,5,0,7,0,8,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step404562 : Forces 13 101 15 [1,2,9,0,5,13,7,0,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404563 : Forces 13 101 15 [1,2,9,14,5,13,7,0,8,0,6,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step432472 : Forces 13 101 16 [1,2,9,0,5,13,7,14,8,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432473 : Forces 13 101 16 [1,2,9,15,5,13,7,14,8,0,6,4] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step432474 : Forces 13 101 16 [1,2,9,0,5,13,7,14,8,15,6,4] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step404564 : Forces 13 101 15 [1,2,9,0,5,13,7,14,8,0,6,4] [] Required := by
  refine splitGap ?_ step432472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404565 : Forces 13 101 15 [1,2,9,0,5,13,7,0,8,14,6,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step350396 : Forces 13 101 14 [1,2,9,0,5,13,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step404562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404564⟩, True.intro⟩, step404565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404566 : Forces 13 101 15 [1,2,9,0,5,0,7,13,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404567 : Forces 13 101 15 [1,2,9,14,5,0,7,13,8,0,6,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step404568 : Forces 13 101 15 [1,2,9,0,5,14,7,13,8,0,6,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step404569 : Forces 13 101 15 [1,2,9,0,5,0,7,13,8,14,6,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step350397 : Forces 13 101 14 [1,2,9,0,5,0,7,13,8,0,6,4] [] Required := by
  refine splitGap ?_ step404566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404567⟩, True.intro⟩, step404568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350398 : Forces 13 101 14 [1,2,9,0,5,0,7,0,8,13,6,4] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step256557 : Forces 13 101 13 [1,2,9,0,5,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350395⟩, True.intro⟩, step350396⟩, True.intro⟩, step350397⟩, True.intro⟩, step350398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169063 : Forces 13 101 12 [1,2,9,0,5,0,7,0,8,0,6,4] [] Required := by
  refine advance 0 3 ?_ step256557
  decide +kernel

theorem step103214 : Forces 13 101 11 [1,2,9,0,5,0,7,0,8,0,6,4] [] Required := by
  refine advance 1 3 ?_ step169063
  decide +kernel

theorem step52225 : Forces 13 101 10 [1,2,9,0,5,0,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103214
  decide +kernel

theorem step169064 : Forces 13 101 12 [1,2,0,9,5,0,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169065 : Forces 13 101 12 [1,2,11,9,5,0,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256558 : Forces 13 101 13 [1,2,0,9,5,11,7,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256559 : Forces 13 101 13 [1,2,12,9,5,11,7,0,8,0,6,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step256560 : Forces 13 101 13 [1,2,0,9,5,11,7,12,8,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step256561 : Forces 13 101 13 [1,2,0,9,5,11,7,0,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step169066 : Forces 13 101 12 [1,2,0,9,5,11,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step256558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256560⟩, True.intro⟩, step256561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169067 : Forces 13 101 12 [1,2,0,9,5,0,7,11,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256562 : Forces 13 101 13 [1,2,0,9,5,0,7,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256563 : Forces 13 101 13 [1,2,12,9,5,0,7,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256564 : Forces 13 101 13 [1,2,0,9,5,12,7,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256565 : Forces 13 101 13 [1,2,0,9,5,0,7,12,8,11,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step169068 : Forces 13 101 12 [1,2,0,9,5,0,7,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step256562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256563⟩, True.intro⟩, True.intro⟩, step256564⟩, True.intro⟩, step256565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103215 : Forces 13 101 11 [1,2,0,9,5,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169065⟩, True.intro⟩, True.intro⟩, step169066⟩, True.intro⟩, step169067⟩, True.intro⟩, step169068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52226 : Forces 13 101 10 [1,2,0,9,5,0,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103215
  decide +kernel

theorem step169069 : Forces 13 101 12 [1,2,0,0,5,9,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169070 : Forces 13 101 12 [1,2,11,0,5,9,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step169071 : Forces 13 101 12 [1,2,0,11,5,9,7,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256566 : Forces 13 101 13 [1,2,0,0,5,9,7,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256567 : Forces 13 101 13 [1,2,12,0,5,9,7,11,8,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256568 : Forces 13 101 13 [1,2,0,12,5,9,7,11,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256569 : Forces 13 101 13 [1,2,0,0,5,9,7,11,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169072 : Forces 13 101 12 [1,2,0,0,5,9,7,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step256566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256567⟩, step256568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169073 : Forces 13 101 12 [1,2,0,0,5,9,7,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103216 : Forces 13 101 11 [1,2,0,0,5,9,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169070⟩, step169071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169072⟩, True.intro⟩, step169073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52227 : Forces 13 101 10 [1,2,0,0,5,9,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103216
  decide +kernel

theorem step169074 : Forces 13 101 12 [1,2,0,0,5,0,7,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step256570 : Forces 13 101 13 [1,2,11,0,5,0,7,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step256571 : Forces 13 101 13 [1,2,11,12,5,0,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256572 : Forces 13 101 13 [1,2,11,0,5,12,7,9,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step256573 : Forces 13 101 13 [1,2,11,0,5,0,7,9,8,12,6,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step169075 : Forces 13 101 12 [1,2,11,0,5,0,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step256570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step256571⟩, True.intro⟩, step256572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169076 : Forces 13 101 12 [1,2,0,11,5,0,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169077 : Forces 13 101 12 [1,2,0,0,5,11,7,9,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169078 : Forces 13 101 12 [1,2,0,0,5,0,7,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103217 : Forces 13 101 11 [1,2,0,0,5,0,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169075⟩, step169076⟩, True.intro⟩, step169077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52228 : Forces 13 101 10 [1,2,0,0,5,0,7,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103217
  decide +kernel

theorem step169079 : Forces 13 101 12 [1,2,0,0,5,0,7,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169080 : Forces 13 101 12 [1,2,11,0,5,0,7,0,8,9,6,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step256574 : Forces 13 101 13 [1,2,0,11,5,0,7,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256575 : Forces 13 101 13 [1,2,12,11,5,0,7,0,8,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256576 : Forces 13 101 13 [1,2,0,11,5,12,7,0,8,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step256577 : Forces 13 101 13 [1,2,0,11,5,0,7,12,8,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169081 : Forces 13 101 12 [1,2,0,11,5,0,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step256574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256575⟩, True.intro⟩, True.intro⟩, step256576⟩, True.intro⟩, step256577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169082 : Forces 13 101 12 [1,2,0,0,5,11,7,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169083 : Forces 13 101 12 [1,2,0,0,5,0,7,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103218 : Forces 13 101 11 [1,2,0,0,5,0,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169080⟩, step169081⟩, True.intro⟩, step169082⟩, True.intro⟩, step169083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52229 : Forces 13 101 10 [1,2,0,0,5,0,7,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103218
  decide +kernel

theorem step23367 : Forces 13 101 9 [1,2,0,0,5,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step52224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52225⟩, step52226⟩, True.intro⟩, step52227⟩, True.intro⟩, step52228⟩, True.intro⟩, step52229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52230 : Forces 13 101 10 [1,2,0,0,5,0,7,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52231 : Forces 13 101 10 [1,2,9,0,5,0,7,0,0,8,6,4] [] Required := by
  refine priced 9999 [(714,p 0xcaa4a0e3c731458a41852082902),(2143,p 0xaa2420e3c63142908),(714,p 0x4c8420318c)] ?_
  decide +kernel

theorem step52232 : Forces 13 101 10 [1,2,0,9,5,0,7,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step52233 : Forces 13 101 10 [1,2,0,0,5,9,7,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step169084 : Forces 13 101 12 [1,2,0,0,5,0,7,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step169085 : Forces 13 101 12 [1,2,11,0,5,0,7,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169086 : Forces 13 101 12 [1,2,0,11,5,0,7,9,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169087 : Forces 13 101 12 [1,2,0,0,5,11,7,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step169088 : Forces 13 101 12 [1,2,0,0,5,0,7,9,11,8,6,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step103219 : Forces 13 101 11 [1,2,0,0,5,0,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step169084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169085⟩, step169086⟩, True.intro⟩, step169087⟩, True.intro⟩, True.intro⟩, step169088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52234 : Forces 13 101 10 [1,2,0,0,5,0,7,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103219
  decide +kernel

theorem step169089 : Forces 13 101 12 [1,2,0,0,5,0,7,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169090 : Forces 13 101 12 [1,2,11,0,5,0,7,0,9,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step256578 : Forces 13 101 13 [1,2,0,11,5,0,7,0,9,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256579 : Forces 13 101 13 [1,2,12,11,5,0,7,0,9,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step256580 : Forces 13 101 13 [1,2,0,11,5,12,7,0,9,8,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step256581 : Forces 13 101 13 [1,2,0,11,5,0,7,12,9,8,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169091 : Forces 13 101 12 [1,2,0,11,5,0,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step256578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256579⟩, True.intro⟩, True.intro⟩, step256580⟩, True.intro⟩, step256581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169092 : Forces 13 101 12 [1,2,0,0,5,11,7,0,9,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step169093 : Forces 13 101 12 [1,2,0,0,5,0,7,11,9,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step103220 : Forces 13 101 11 [1,2,0,0,5,0,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step169089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169090⟩, step169091⟩, True.intro⟩, step169092⟩, True.intro⟩, step169093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52235 : Forces 13 101 10 [1,2,0,0,5,0,7,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103220
  decide +kernel

theorem step23368 : Forces 13 101 9 [1,2,0,0,5,0,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step52230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52231⟩, step52232⟩, True.intro⟩, step52233⟩, True.intro⟩, step52234⟩, step52235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10769 : Forces 13 101 8 [1,2,0,0,5,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23363⟩, step23364⟩, True.intro⟩, step23365⟩, True.intro⟩, step23366⟩, step23367⟩, step23368⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
