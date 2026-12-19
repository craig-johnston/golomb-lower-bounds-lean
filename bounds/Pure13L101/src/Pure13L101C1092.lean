import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35019 : Forces 13 101 9 [1,5,0,3,0,0,4,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35020 : Forces 13 101 9 [1,5,8,3,0,0,4,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step134564 : Forces 13 101 11 [1,5,0,3,8,0,4,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step134565 : Forces 13 101 11 [1,5,10,3,8,0,4,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step134566 : Forces 13 101 11 [1,5,0,3,8,10,4,0,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x19655250710830841442082c518828c2),(1,p 0x6594c941c420c2c418820c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step303418 : Forces 13 101 13 [1,5,0,3,8,0,4,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step303419 : Forces 13 101 13 [1,5,12,3,8,0,4,10,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step303420 : Forces 13 101 13 [1,5,0,3,8,12,4,10,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32c94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step303421 : Forces 13 101 13 [1,5,0,3,8,0,4,10,12,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48b520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step377029 : Forces 13 101 14 [1,5,0,3,8,0,4,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377030 : Forces 13 101 14 [1,5,13,3,8,0,4,10,0,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step377031 : Forces 13 101 14 [1,5,0,3,8,13,4,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step438495 : Forces 13 101 16 [1,5,0,3,8,0,4,10,13,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438496 : Forces 13 101 16 [1,5,15,3,8,0,4,10,13,12,7,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step438497 : Forces 13 101 16 [1,5,0,3,8,15,4,10,13,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step418229 : Forces 13 101 15 [1,5,0,3,8,0,4,10,13,12,7,2] [] Required := by
  refine splitGap ?_ step438495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438496⟩, True.intro⟩, True.intro⟩, step438497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377032 : Forces 13 101 14 [1,5,0,3,8,0,4,10,13,12,7,2] [] Required := by
  refine advance 6 8 ?_ step418229
  decide +kernel

theorem step303422 : Forces 13 101 13 [1,5,0,3,8,0,4,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step377029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377030⟩, True.intro⟩, True.intro⟩, step377031⟩, True.intro⟩, True.intro⟩, step377032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210841 : Forces 13 101 12 [1,5,0,3,8,0,4,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step303418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303419⟩, True.intro⟩, True.intro⟩, step303420⟩, True.intro⟩, True.intro⟩, step303421⟩, step303422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134567 : Forces 13 101 11 [1,5,0,3,8,0,4,10,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step210841
  decide +kernel

theorem step303423 : Forces 13 101 13 [1,5,0,3,8,0,4,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303424 : Forces 13 101 13 [1,5,12,3,8,0,4,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step377033 : Forces 13 101 14 [1,5,0,3,8,12,4,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377034 : Forces 13 101 14 [1,5,13,3,8,12,4,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step377035 : Forces 13 101 14 [1,5,0,3,8,12,4,13,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step377036 : Forces 13 101 14 [1,5,0,3,8,12,4,0,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step303425 : Forces 13 101 13 [1,5,0,3,8,12,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step377033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377035⟩, True.intro⟩, step377036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377037 : Forces 13 101 14 [1,5,0,3,8,0,4,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377038 : Forces 13 101 14 [1,5,13,3,8,0,4,12,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step377039 : Forces 13 101 14 [1,5,0,3,8,13,4,12,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step377040 : Forces 13 101 14 [1,5,0,3,8,0,4,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step303426 : Forces 13 101 13 [1,5,0,3,8,0,4,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step377037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377038⟩, True.intro⟩, True.intro⟩, step377039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377041 : Forces 13 101 14 [1,5,0,3,8,0,4,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377042 : Forces 13 101 14 [1,5,13,3,8,0,4,0,10,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step377043 : Forces 13 101 14 [1,5,0,3,8,13,4,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step418230 : Forces 13 101 15 [1,5,0,3,8,0,4,13,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418231 : Forces 13 101 15 [1,5,14,3,8,0,4,13,10,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step418232 : Forces 13 101 15 [1,5,0,3,8,14,4,13,10,12,7,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step377044 : Forces 13 101 14 [1,5,0,3,8,0,4,13,10,12,7,2] [] Required := by
  refine splitGap ?_ step418230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418231⟩, True.intro⟩, True.intro⟩, step418232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303427 : Forces 13 101 13 [1,5,0,3,8,0,4,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step377041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377042⟩, True.intro⟩, True.intro⟩, step377043⟩, True.intro⟩, step377044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210842 : Forces 13 101 12 [1,5,0,3,8,0,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step303423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303424⟩, True.intro⟩, True.intro⟩, step303425⟩, True.intro⟩, step303426⟩, True.intro⟩, step303427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134568 : Forces 13 101 11 [1,5,0,3,8,0,4,0,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step210842
  decide +kernel

theorem step303428 : Forces 13 101 13 [1,5,0,3,8,0,4,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303429 : Forces 13 101 13 [1,5,12,3,8,0,4,0,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377045 : Forces 13 101 14 [1,5,0,3,8,12,4,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step377046 : Forces 13 101 14 [1,5,13,3,8,12,4,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377047 : Forces 13 101 14 [1,5,0,3,8,12,4,13,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step377048 : Forces 13 101 14 [1,5,0,3,8,12,4,0,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step303430 : Forces 13 101 13 [1,5,0,3,8,12,4,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step377045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377047⟩, step377048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377049 : Forces 13 101 14 [1,5,0,3,8,0,4,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377050 : Forces 13 101 14 [1,5,13,3,8,0,4,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377051 : Forces 13 101 14 [1,5,0,3,8,13,4,12,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step418233 : Forces 13 101 15 [1,5,0,3,8,0,4,12,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418234 : Forces 13 101 15 [1,5,14,3,8,0,4,12,13,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step418235 : Forces 13 101 15 [1,5,0,3,8,14,4,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step377052 : Forces 13 101 14 [1,5,0,3,8,0,4,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step418233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418234⟩, True.intro⟩, True.intro⟩, step418235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303431 : Forces 13 101 13 [1,5,0,3,8,0,4,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step377049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377050⟩, True.intro⟩, True.intro⟩, step377051⟩, True.intro⟩, True.intro⟩, step377052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377053 : Forces 13 101 14 [1,5,0,3,8,0,4,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377054 : Forces 13 101 14 [1,5,13,3,8,0,4,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377055 : Forces 13 101 14 [1,5,0,3,8,13,4,0,12,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step377056 : Forces 13 101 14 [1,5,0,3,8,0,4,13,12,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step303432 : Forces 13 101 13 [1,5,0,3,8,0,4,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step377053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377054⟩, True.intro⟩, True.intro⟩, step377055⟩, True.intro⟩, step377056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210843 : Forces 13 101 12 [1,5,0,3,8,0,4,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step303428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303429⟩, True.intro⟩, True.intro⟩, step303430⟩, True.intro⟩, step303431⟩, step303432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134569 : Forces 13 101 11 [1,5,0,3,8,0,4,0,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step210843
  decide +kernel

theorem step74731 : Forces 13 101 10 [1,5,0,3,8,0,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step134564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134565⟩, True.intro⟩, True.intro⟩, step134566⟩, True.intro⟩, step134567⟩, step134568⟩, step134569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35021 : Forces 13 101 9 [1,5,0,3,8,0,4,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74731
  decide +kernel

theorem step134570 : Forces 13 101 11 [1,5,0,3,0,8,4,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134571 : Forces 13 101 11 [1,5,10,3,0,8,4,0,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step134572 : Forces 13 101 11 [1,5,0,3,10,8,4,0,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x19655250710830841442082c518828c2),(1,p 0x6594c941c420c2c418820c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step210844 : Forces 13 101 12 [1,5,0,3,0,8,4,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210845 : Forces 13 101 12 [1,5,11,3,0,8,4,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step210846 : Forces 13 101 12 [1,5,0,3,11,8,4,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step377057 : Forces 13 101 14 [1,5,0,3,0,8,4,10,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377058 : Forces 13 101 14 [1,5,13,3,0,8,4,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step377059 : Forces 13 101 14 [1,5,0,3,13,8,4,10,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step377060 : Forces 13 101 14 [1,5,0,3,0,8,4,10,11,13,7,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step303433 : Forces 13 101 13 [1,5,0,3,0,8,4,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step377057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377058⟩, True.intro⟩, step377059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210847 : Forces 13 101 12 [1,5,0,3,0,8,4,10,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step303433
  decide +kernel

theorem step377061 : Forces 13 101 14 [1,5,0,3,0,8,4,10,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377062 : Forces 13 101 14 [1,5,13,3,0,8,4,10,0,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step438498 : Forces 13 101 16 [1,5,0,3,13,8,4,10,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438499 : Forces 13 101 16 [1,5,15,3,13,8,4,10,0,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438500 : Forces 13 101 16 [1,5,0,3,13,8,4,10,15,11,7,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step418236 : Forces 13 101 15 [1,5,0,3,13,8,4,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step438498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377063 : Forces 13 101 14 [1,5,0,3,13,8,4,10,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step418236
  decide +kernel

theorem step438501 : Forces 13 101 16 [1,5,0,3,0,8,4,10,13,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step438502 : Forces 13 101 16 [1,5,15,3,0,8,4,10,13,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438503 : Forces 13 101 16 [1,5,0,3,15,8,4,10,13,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step418237 : Forces 13 101 15 [1,5,0,3,0,8,4,10,13,11,7,2] [] Required := by
  refine splitGap ?_ step438501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438502⟩, True.intro⟩, step438503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377064 : Forces 13 101 14 [1,5,0,3,0,8,4,10,13,11,7,2] [] Required := by
  refine advance 6 8 ?_ step418237
  decide +kernel

theorem step303434 : Forces 13 101 13 [1,5,0,3,0,8,4,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step377061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377062⟩, True.intro⟩, step377063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210848 : Forces 13 101 12 [1,5,0,3,0,8,4,10,0,11,7,2] [] Required := by
  refine advance 5 7 ?_ step303434
  decide +kernel

theorem step134573 : Forces 13 101 11 [1,5,0,3,0,8,4,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step210844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210845⟩, True.intro⟩, step210846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210847⟩, step210848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210849 : Forces 13 101 12 [1,5,0,3,0,8,4,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210850 : Forces 13 101 12 [1,5,11,3,0,8,4,0,10,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x19294926420e21061a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step210851 : Forces 13 101 12 [1,5,0,3,11,8,4,0,10,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0xc98a49931071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(513,p 0xa5284210)] ?_
  decide +kernel

theorem step377065 : Forces 13 101 14 [1,5,0,3,0,8,4,11,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377066 : Forces 13 101 14 [1,5,13,3,0,8,4,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step377067 : Forces 13 101 14 [1,5,0,3,13,8,4,11,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step377068 : Forces 13 101 14 [1,5,0,3,0,8,4,11,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step303435 : Forces 13 101 13 [1,5,0,3,0,8,4,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step377065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377066⟩, True.intro⟩, step377067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210852 : Forces 13 101 12 [1,5,0,3,0,8,4,11,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step303435
  decide +kernel

theorem step377069 : Forces 13 101 14 [1,5,0,3,0,8,4,0,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step377070 : Forces 13 101 14 [1,5,13,3,0,8,4,0,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step377071 : Forces 13 101 14 [1,5,0,3,13,8,4,0,10,11,7,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step377072 : Forces 13 101 14 [1,5,0,3,0,8,4,13,10,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step303436 : Forces 13 101 13 [1,5,0,3,0,8,4,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step377069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377070⟩, True.intro⟩, step377071⟩, True.intro⟩, True.intro⟩, step377072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210853 : Forces 13 101 12 [1,5,0,3,0,8,4,0,10,11,7,2] [] Required := by
  refine advance 5 7 ?_ step303436
  decide +kernel

theorem step134574 : Forces 13 101 11 [1,5,0,3,0,8,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step210849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210850⟩, True.intro⟩, step210851⟩, True.intro⟩, True.intro⟩, step210852⟩, True.intro⟩, step210853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210854 : Forces 13 101 12 [1,5,0,3,0,8,4,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210855 : Forces 13 101 12 [1,5,11,3,0,8,4,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step210856 : Forces 13 101 12 [1,5,0,3,11,8,4,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step377073 : Forces 13 101 14 [1,5,0,3,0,8,4,11,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377074 : Forces 13 101 14 [1,5,13,3,0,8,4,11,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418238 : Forces 13 101 15 [1,5,0,3,13,8,4,11,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418239 : Forces 13 101 15 [1,5,14,3,13,8,4,11,0,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step418240 : Forces 13 101 15 [1,5,0,3,13,8,4,11,14,10,7,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step377075 : Forces 13 101 14 [1,5,0,3,13,8,4,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step418238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377076 : Forces 13 101 14 [1,5,0,3,0,8,4,11,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step303437 : Forces 13 101 13 [1,5,0,3,0,8,4,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step377073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377074⟩, True.intro⟩, step377075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210857 : Forces 13 101 12 [1,5,0,3,0,8,4,11,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step303437
  decide +kernel

theorem step377077 : Forces 13 101 14 [1,5,0,3,0,8,4,0,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step377078 : Forces 13 101 14 [1,5,13,3,0,8,4,0,11,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377079 : Forces 13 101 14 [1,5,0,3,13,8,4,0,11,10,7,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step377080 : Forces 13 101 14 [1,5,0,3,0,8,4,13,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step303438 : Forces 13 101 13 [1,5,0,3,0,8,4,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step377077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377078⟩, True.intro⟩, step377079⟩, True.intro⟩, True.intro⟩, step377080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210858 : Forces 13 101 12 [1,5,0,3,0,8,4,0,11,10,7,2] [] Required := by
  refine advance 5 7 ?_ step303438
  decide +kernel

theorem step134575 : Forces 13 101 11 [1,5,0,3,0,8,4,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step210854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210855⟩, True.intro⟩, step210856⟩, True.intro⟩, True.intro⟩, step210857⟩, step210858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74732 : Forces 13 101 10 [1,5,0,3,0,8,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step134570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134571⟩, True.intro⟩, step134572⟩, True.intro⟩, True.intro⟩, step134573⟩, step134574⟩, step134575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35022 : Forces 13 101 9 [1,5,0,3,0,8,4,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74732
  decide +kernel

theorem step134576 : Forces 13 101 11 [1,5,0,3,0,0,4,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134577 : Forces 13 101 11 [1,5,10,3,0,0,4,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step210859 : Forces 13 101 12 [1,5,0,3,10,0,4,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step210860 : Forces 13 101 12 [1,5,11,3,10,0,4,8,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step210861 : Forces 13 101 12 [1,5,0,3,10,11,4,8,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step418241 : Forces 13 101 15 [1,5,0,3,10,0,4,8,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step418242 : Forces 13 101 15 [1,5,14,3,10,0,4,8,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step418243 : Forces 13 101 15 [1,5,0,3,10,14,4,8,11,0,7,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step418244 : Forces 13 101 15 [1,5,0,3,10,0,4,8,11,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step377081 : Forces 13 101 14 [1,5,0,3,10,0,4,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step418241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418242⟩, True.intro⟩, True.intro⟩, step418243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303439 : Forces 13 101 13 [1,5,0,3,10,0,4,8,11,0,7,2] [] Required := by
  refine advance 3 5 ?_ step377081
  decide +kernel

theorem step210862 : Forces 13 101 12 [1,5,0,3,10,0,4,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step303439
  decide +kernel

theorem step418245 : Forces 13 101 15 [1,5,0,3,10,0,4,8,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418246 : Forces 13 101 15 [1,5,14,3,10,0,4,8,0,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step418247 : Forces 13 101 15 [1,5,0,3,10,14,4,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step438504 : Forces 13 101 16 [1,5,0,3,10,0,4,8,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438505 : Forces 13 101 16 [1,5,15,3,10,0,4,8,14,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438506 : Forces 13 101 16 [1,5,0,3,10,15,4,8,14,11,7,2] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step418248 : Forces 13 101 15 [1,5,0,3,10,0,4,8,14,11,7,2] [] Required := by
  refine splitGap ?_ step438504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438505⟩, True.intro⟩, True.intro⟩, step438506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377082 : Forces 13 101 14 [1,5,0,3,10,0,4,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step418245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418246⟩, True.intro⟩, True.intro⟩, step418247⟩, True.intro⟩, True.intro⟩, step418248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303440 : Forces 13 101 13 [1,5,0,3,10,0,4,8,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step377082
  decide +kernel

theorem step210863 : Forces 13 101 12 [1,5,0,3,10,0,4,8,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step303440
  decide +kernel

theorem step134578 : Forces 13 101 11 [1,5,0,3,10,0,4,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step210859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210860⟩, True.intro⟩, True.intro⟩, step210861⟩, True.intro⟩, True.intro⟩, step210862⟩, step210863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210864 : Forces 13 101 12 [1,5,0,3,0,10,4,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210865 : Forces 13 101 12 [1,5,11,3,0,10,4,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step210866 : Forces 13 101 12 [1,5,0,3,11,10,4,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step377083 : Forces 13 101 14 [1,5,0,3,0,10,4,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377084 : Forces 13 101 14 [1,5,13,3,0,10,4,8,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step377085 : Forces 13 101 14 [1,5,0,3,13,10,4,8,11,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377086 : Forces 13 101 14 [1,5,0,3,0,10,4,8,11,13,7,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step303441 : Forces 13 101 13 [1,5,0,3,0,10,4,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step377083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377084⟩, True.intro⟩, step377085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210867 : Forces 13 101 12 [1,5,0,3,0,10,4,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step303441
  decide +kernel

theorem step377087 : Forces 13 101 14 [1,5,0,3,0,10,4,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377088 : Forces 13 101 14 [1,5,13,3,0,10,4,8,0,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step438507 : Forces 13 101 16 [1,5,0,3,13,10,4,8,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438508 : Forces 13 101 16 [1,5,15,3,13,10,4,8,0,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438509 : Forces 13 101 16 [1,5,0,3,13,10,4,8,15,11,7,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step418249 : Forces 13 101 15 [1,5,0,3,13,10,4,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step438507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377089 : Forces 13 101 14 [1,5,0,3,13,10,4,8,0,11,7,2] [] Required := by
  refine advance 5 7 ?_ step418249
  decide +kernel

theorem step438510 : Forces 13 101 16 [1,5,0,3,0,10,4,8,13,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step438511 : Forces 13 101 16 [1,5,15,3,0,10,4,8,13,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438512 : Forces 13 101 16 [1,5,0,3,15,10,4,8,13,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step418250 : Forces 13 101 15 [1,5,0,3,0,10,4,8,13,11,7,2] [] Required := by
  refine splitGap ?_ step438510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438511⟩, True.intro⟩, step438512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377090 : Forces 13 101 14 [1,5,0,3,0,10,4,8,13,11,7,2] [] Required := by
  refine advance 5 7 ?_ step418250
  decide +kernel

theorem step303442 : Forces 13 101 13 [1,5,0,3,0,10,4,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step377087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377088⟩, True.intro⟩, step377089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210868 : Forces 13 101 12 [1,5,0,3,0,10,4,8,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step303442
  decide +kernel

theorem step134579 : Forces 13 101 11 [1,5,0,3,0,10,4,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step210864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210865⟩, True.intro⟩, step210866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210867⟩, step210868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210869 : Forces 13 101 12 [1,5,0,3,0,0,4,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210870 : Forces 13 101 12 [1,5,11,3,0,0,4,8,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x64a52479a2948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step377091 : Forces 13 101 14 [1,5,0,3,11,0,4,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377092 : Forces 13 101 14 [1,5,13,3,11,0,4,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step377093 : Forces 13 101 14 [1,5,0,3,11,13,4,8,10,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step377094 : Forces 13 101 14 [1,5,0,3,11,0,4,8,10,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step303443 : Forces 13 101 13 [1,5,0,3,11,0,4,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step377091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377092⟩, True.intro⟩, True.intro⟩, step377093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210871 : Forces 13 101 12 [1,5,0,3,11,0,4,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step303443
  decide +kernel

theorem step377095 : Forces 13 101 14 [1,5,0,3,0,11,4,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377096 : Forces 13 101 14 [1,5,13,3,0,11,4,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step377097 : Forces 13 101 14 [1,5,0,3,13,11,4,8,10,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step377098 : Forces 13 101 14 [1,5,0,3,0,11,4,8,10,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step303444 : Forces 13 101 13 [1,5,0,3,0,11,4,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step377095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377096⟩, True.intro⟩, step377097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210872 : Forces 13 101 12 [1,5,0,3,0,11,4,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step303444
  decide +kernel

theorem step210873 : Forces 13 101 12 [1,5,0,3,0,0,4,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step134580 : Forces 13 101 11 [1,5,0,3,0,0,4,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step210869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210870⟩, True.intro⟩, step210871⟩, step210872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210874 : Forces 13 101 12 [1,5,0,3,0,0,4,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210875 : Forces 13 101 12 [1,5,11,3,0,0,4,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step377099 : Forces 13 101 14 [1,5,0,3,11,0,4,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377100 : Forces 13 101 14 [1,5,13,3,11,0,4,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step377101 : Forces 13 101 14 [1,5,0,3,11,13,4,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step377102 : Forces 13 101 14 [1,5,0,3,11,0,4,8,13,10,7,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step303445 : Forces 13 101 13 [1,5,0,3,11,0,4,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step377099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377100⟩, True.intro⟩, True.intro⟩, step377101⟩, True.intro⟩, True.intro⟩, step377102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210876 : Forces 13 101 12 [1,5,0,3,11,0,4,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step303445
  decide +kernel

theorem step377103 : Forces 13 101 14 [1,5,0,3,0,11,4,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377104 : Forces 13 101 14 [1,5,13,3,0,11,4,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418251 : Forces 13 101 15 [1,5,0,3,13,11,4,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418252 : Forces 13 101 15 [1,5,14,3,13,11,4,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step418253 : Forces 13 101 15 [1,5,0,3,13,11,4,8,14,10,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step377105 : Forces 13 101 14 [1,5,0,3,13,11,4,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step418251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377106 : Forces 13 101 14 [1,5,0,3,0,11,4,8,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step303446 : Forces 13 101 13 [1,5,0,3,0,11,4,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step377103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377104⟩, True.intro⟩, step377105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210877 : Forces 13 101 12 [1,5,0,3,0,11,4,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step303446
  decide +kernel

theorem step210878 : Forces 13 101 12 [1,5,0,3,0,0,4,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134581 : Forces 13 101 11 [1,5,0,3,0,0,4,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step210874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210875⟩, True.intro⟩, step210876⟩, step210877⟩, True.intro⟩, True.intro⟩, step210878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74733 : Forces 13 101 10 [1,5,0,3,0,0,4,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step134576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134577⟩, True.intro⟩, step134578⟩, step134579⟩, True.intro⟩, True.intro⟩, step134580⟩, step134581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35023 : Forces 13 101 9 [1,5,0,3,0,0,4,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74733
  decide +kernel

theorem step134582 : Forces 13 101 11 [1,5,0,3,0,0,4,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134583 : Forces 13 101 11 [1,5,10,3,0,0,4,0,8,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step210879 : Forces 13 101 12 [1,5,0,3,10,0,4,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210880 : Forces 13 101 12 [1,5,11,3,10,0,4,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step303447 : Forces 13 101 13 [1,5,0,3,10,11,4,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303448 : Forces 13 101 13 [1,5,12,3,10,11,4,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step303449 : Forces 13 101 13 [1,5,0,3,10,11,4,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step303450 : Forces 13 101 13 [1,5,0,3,10,11,4,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step210881 : Forces 13 101 12 [1,5,0,3,10,11,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step303447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303449⟩, True.intro⟩, step303450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303451 : Forces 13 101 13 [1,5,0,3,10,0,4,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step303452 : Forces 13 101 13 [1,5,12,3,10,0,4,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303453 : Forces 13 101 13 [1,5,0,3,10,12,4,11,8,0,7,2] [] Required := by
  refine priced 9999 [(556,p 0xc98a48b520528e2c518828c2),(555,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step303454 : Forces 13 101 13 [1,5,0,3,10,0,4,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step210882 : Forces 13 101 12 [1,5,0,3,10,0,4,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step303451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303452⟩, True.intro⟩, True.intro⟩, step303453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303455 : Forces 13 101 13 [1,5,0,3,10,0,4,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303456 : Forces 13 101 13 [1,5,12,3,10,0,4,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step303457 : Forces 13 101 13 [1,5,0,3,10,12,4,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step303458 : Forces 13 101 13 [1,5,0,3,10,0,4,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210883 : Forces 13 101 12 [1,5,0,3,10,0,4,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step303455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303456⟩, True.intro⟩, True.intro⟩, step303457⟩, True.intro⟩, step303458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134584 : Forces 13 101 11 [1,5,0,3,10,0,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step210879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210880⟩, True.intro⟩, True.intro⟩, step210881⟩, True.intro⟩, step210882⟩, True.intro⟩, step210883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210884 : Forces 13 101 12 [1,5,0,3,0,10,4,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210885 : Forces 13 101 12 [1,5,11,3,0,10,4,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step210886 : Forces 13 101 12 [1,5,0,3,11,10,4,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step303459 : Forces 13 101 13 [1,5,0,3,0,10,4,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303460 : Forces 13 101 13 [1,5,12,3,0,10,4,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303461 : Forces 13 101 13 [1,5,0,3,12,10,4,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step303462 : Forces 13 101 13 [1,5,0,3,0,10,4,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step210887 : Forces 13 101 12 [1,5,0,3,0,10,4,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step303459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303460⟩, True.intro⟩, step303461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303463 : Forces 13 101 13 [1,5,0,3,0,10,4,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303464 : Forces 13 101 13 [1,5,12,3,0,10,4,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step303465 : Forces 13 101 13 [1,5,0,3,12,10,4,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step303466 : Forces 13 101 13 [1,5,0,3,0,10,4,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210888 : Forces 13 101 12 [1,5,0,3,0,10,4,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step303463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303464⟩, True.intro⟩, step303465⟩, True.intro⟩, True.intro⟩, step303466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134585 : Forces 13 101 11 [1,5,0,3,0,10,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step210884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210885⟩, True.intro⟩, step210886⟩, True.intro⟩, True.intro⟩, step210887⟩, True.intro⟩, step210888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210889 : Forces 13 101 12 [1,5,0,3,0,0,4,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210890 : Forces 13 101 12 [1,5,11,3,0,0,4,10,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step210891 : Forces 13 101 12 [1,5,0,3,11,0,4,10,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step303467 : Forces 13 101 13 [1,5,0,3,0,11,4,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303468 : Forces 13 101 13 [1,5,12,3,0,11,4,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step303469 : Forces 13 101 13 [1,5,0,3,12,11,4,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303470 : Forces 13 101 13 [1,5,0,3,0,11,4,10,8,12,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step210892 : Forces 13 101 12 [1,5,0,3,0,11,4,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step303467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303468⟩, True.intro⟩, step303469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210893 : Forces 13 101 12 [1,5,0,3,0,0,4,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step134586 : Forces 13 101 11 [1,5,0,3,0,0,4,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step210889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210890⟩, True.intro⟩, step210891⟩, step210892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210894 : Forces 13 101 12 [1,5,0,3,0,0,4,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210895 : Forces 13 101 12 [1,5,11,3,0,0,4,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step303471 : Forces 13 101 13 [1,5,0,3,11,0,4,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303472 : Forces 13 101 13 [1,5,12,3,11,0,4,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303473 : Forces 13 101 13 [1,5,0,3,11,12,4,0,8,10,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step303474 : Forces 13 101 13 [1,5,0,3,11,0,4,12,8,10,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210896 : Forces 13 101 12 [1,5,0,3,11,0,4,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step303471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303472⟩, True.intro⟩, True.intro⟩, step303473⟩, True.intro⟩, step303474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303475 : Forces 13 101 13 [1,5,0,3,0,11,4,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303476 : Forces 13 101 13 [1,5,12,3,0,11,4,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303477 : Forces 13 101 13 [1,5,0,3,12,11,4,0,8,10,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step303478 : Forces 13 101 13 [1,5,0,3,0,11,4,12,8,10,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step210897 : Forces 13 101 12 [1,5,0,3,0,11,4,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step303475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303476⟩, True.intro⟩, step303477⟩, True.intro⟩, True.intro⟩, step303478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210898 : Forces 13 101 12 [1,5,0,3,0,0,4,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134587 : Forces 13 101 11 [1,5,0,3,0,0,4,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step210894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210895⟩, True.intro⟩, step210896⟩, step210897⟩, True.intro⟩, step210898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74734 : Forces 13 101 10 [1,5,0,3,0,0,4,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step134582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134583⟩, True.intro⟩, step134584⟩, step134585⟩, True.intro⟩, step134586⟩, True.intro⟩, step134587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35024 : Forces 13 101 9 [1,5,0,3,0,0,4,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74734
  decide +kernel

theorem step134588 : Forces 13 101 11 [1,5,0,3,0,0,4,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134589 : Forces 13 101 11 [1,5,10,3,0,0,4,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step210899 : Forces 13 101 12 [1,5,0,3,10,0,4,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210900 : Forces 13 101 12 [1,5,11,3,10,0,4,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210901 : Forces 13 101 12 [1,5,0,3,10,11,4,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step210902 : Forces 13 101 12 [1,5,0,3,10,0,4,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step303479 : Forces 13 101 13 [1,5,0,3,10,0,4,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303480 : Forces 13 101 13 [1,5,12,3,10,0,4,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303481 : Forces 13 101 13 [1,5,0,3,10,12,4,0,11,8,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step303482 : Forces 13 101 13 [1,5,0,3,10,0,4,12,11,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210903 : Forces 13 101 12 [1,5,0,3,10,0,4,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step303479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303480⟩, True.intro⟩, True.intro⟩, step303481⟩, True.intro⟩, step303482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134590 : Forces 13 101 11 [1,5,0,3,10,0,4,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step210899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210900⟩, True.intro⟩, True.intro⟩, step210901⟩, True.intro⟩, step210902⟩, step210903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210904 : Forces 13 101 12 [1,5,0,3,0,10,4,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210905 : Forces 13 101 12 [1,5,11,3,0,10,4,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210906 : Forces 13 101 12 [1,5,0,3,11,10,4,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step210907 : Forces 13 101 12 [1,5,0,3,0,10,4,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step303483 : Forces 13 101 13 [1,5,0,3,0,10,4,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303484 : Forces 13 101 13 [1,5,12,3,0,10,4,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303485 : Forces 13 101 13 [1,5,0,3,12,10,4,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303486 : Forces 13 101 13 [1,5,0,3,0,10,4,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step210908 : Forces 13 101 12 [1,5,0,3,0,10,4,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step303483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303484⟩, True.intro⟩, step303485⟩, True.intro⟩, True.intro⟩, step303486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134591 : Forces 13 101 11 [1,5,0,3,0,10,4,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step210904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210905⟩, True.intro⟩, step210906⟩, True.intro⟩, True.intro⟩, step210907⟩, step210908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210909 : Forces 13 101 12 [1,5,0,3,0,0,4,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210910 : Forces 13 101 12 [1,5,11,3,0,0,4,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210911 : Forces 13 101 12 [1,5,0,3,11,0,4,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step210912 : Forces 13 101 12 [1,5,0,3,0,11,4,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step210913 : Forces 13 101 12 [1,5,0,3,0,0,4,10,11,8,7,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134592 : Forces 13 101 11 [1,5,0,3,0,0,4,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step210909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210910⟩, True.intro⟩, step210911⟩, step210912⟩, True.intro⟩, True.intro⟩, step210913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210914 : Forces 13 101 12 [1,5,0,3,0,0,4,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210915 : Forces 13 101 12 [1,5,11,3,0,0,4,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303487 : Forces 13 101 13 [1,5,0,3,11,0,4,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303488 : Forces 13 101 13 [1,5,12,3,11,0,4,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303489 : Forces 13 101 13 [1,5,0,3,11,12,4,0,10,8,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step303490 : Forces 13 101 13 [1,5,0,3,11,0,4,12,10,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210916 : Forces 13 101 12 [1,5,0,3,11,0,4,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step303487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303488⟩, True.intro⟩, True.intro⟩, step303489⟩, True.intro⟩, step303490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210917 : Forces 13 101 12 [1,5,0,3,0,11,4,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step210918 : Forces 13 101 12 [1,5,0,3,0,0,4,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step134593 : Forces 13 101 11 [1,5,0,3,0,0,4,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step210914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210915⟩, True.intro⟩, step210916⟩, step210917⟩, True.intro⟩, step210918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74735 : Forces 13 101 10 [1,5,0,3,0,0,4,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step134588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134589⟩, True.intro⟩, step134590⟩, step134591⟩, True.intro⟩, step134592⟩, step134593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35025 : Forces 13 101 9 [1,5,0,3,0,0,4,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74735
  decide +kernel

theorem step15587 : Forces 13 101 8 [1,5,0,3,0,0,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35020⟩, True.intro⟩, step35021⟩, step35022⟩, True.intro⟩, step35023⟩, step35024⟩, step35025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2872 : Forces 13 101 6 [1,0,5,3,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10004 [(96,p 0x1965964c41c9a6414820a31e3882),(85,p 0x1965964c41c9a2394818a3162882),(1053,p 0x196594c941c89e314814a3122082),(309,p 0x196554c941c896294814a3122082),(276,p 0x19294a22420e)] ?_
  decide +kernel

end Pure13L101
