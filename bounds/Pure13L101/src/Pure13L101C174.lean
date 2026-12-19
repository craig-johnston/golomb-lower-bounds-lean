import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24475 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step24476 : Forces 13 101 9 [1,2,8,6,0,0,7,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step106131 : Forces 13 101 11 [1,2,0,6,8,0,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step106132 : Forces 13 101 11 [1,2,10,6,8,0,7,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step171344 : Forces 13 101 12 [1,2,0,6,8,10,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171345 : Forces 13 101 12 [1,2,11,6,8,10,7,0,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step171346 : Forces 13 101 12 [1,2,0,6,8,10,7,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259053 : Forces 13 101 13 [1,2,0,6,8,10,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259054 : Forces 13 101 13 [1,2,12,6,8,10,7,0,11,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step351608 : Forces 13 101 14 [1,2,0,6,8,10,7,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351609 : Forces 13 101 14 [1,2,13,6,8,10,7,12,11,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step351610 : Forces 13 101 14 [1,2,0,6,8,10,7,12,11,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step259055 : Forces 13 101 13 [1,2,0,6,8,10,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step351608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259056 : Forces 13 101 13 [1,2,0,6,8,10,7,0,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171347 : Forces 13 101 12 [1,2,0,6,8,10,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259055⟩, True.intro⟩, step259056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259057 : Forces 13 101 13 [1,2,0,6,8,10,7,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step259058 : Forces 13 101 13 [1,2,12,6,8,10,7,0,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step351611 : Forces 13 101 14 [1,2,0,6,8,10,7,12,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351612 : Forces 13 101 14 [1,2,13,6,8,10,7,12,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351613 : Forces 13 101 14 [1,2,0,6,8,10,7,12,13,11,5,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step259059 : Forces 13 101 13 [1,2,0,6,8,10,7,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step351611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351614 : Forces 13 101 14 [1,2,0,6,8,10,7,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351615 : Forces 13 101 14 [1,2,13,6,8,10,7,0,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351616 : Forces 13 101 14 [1,2,0,6,8,10,7,13,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step259060 : Forces 13 101 13 [1,2,0,6,8,10,7,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step351614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171348 : Forces 13 101 12 [1,2,0,6,8,10,7,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step259057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259059⟩, step259060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106133 : Forces 13 101 11 [1,2,0,6,8,10,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171346⟩, step171347⟩, step171348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171349 : Forces 13 101 12 [1,2,0,6,8,0,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171350 : Forces 13 101 12 [1,2,11,6,8,0,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step259061 : Forces 13 101 13 [1,2,0,6,8,11,7,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259062 : Forces 13 101 13 [1,2,12,6,8,11,7,10,0,0,5,4] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step351617 : Forces 13 101 14 [1,2,0,6,8,11,7,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351618 : Forces 13 101 14 [1,2,13,6,8,11,7,10,12,0,5,4] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step351619 : Forces 13 101 14 [1,2,0,6,8,11,7,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step259063 : Forces 13 101 13 [1,2,0,6,8,11,7,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step351617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259064 : Forces 13 101 13 [1,2,0,6,8,11,7,10,0,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step171351 : Forces 13 101 12 [1,2,0,6,8,11,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step259061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259063⟩, step259064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259065 : Forces 13 101 13 [1,2,0,6,8,0,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259066 : Forces 13 101 13 [1,2,12,6,8,0,7,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step351620 : Forces 13 101 14 [1,2,0,6,8,12,7,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351621 : Forces 13 101 14 [1,2,13,6,8,12,7,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step351622 : Forces 13 101 14 [1,2,0,6,8,12,7,10,11,13,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step259067 : Forces 13 101 13 [1,2,0,6,8,12,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step351620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259068 : Forces 13 101 13 [1,2,0,6,8,0,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171352 : Forces 13 101 12 [1,2,0,6,8,0,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step259065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259066⟩, True.intro⟩, True.intro⟩, step259067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259069 : Forces 13 101 13 [1,2,0,6,8,0,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259070 : Forces 13 101 13 [1,2,12,6,8,0,7,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259071 : Forces 13 101 13 [1,2,0,6,8,12,7,10,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351623 : Forces 13 101 14 [1,2,0,6,8,0,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351624 : Forces 13 101 14 [1,2,13,6,8,0,7,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351625 : Forces 13 101 14 [1,2,0,6,8,13,7,10,12,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step259072 : Forces 13 101 13 [1,2,0,6,8,0,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351624⟩, True.intro⟩, True.intro⟩, step351625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171353 : Forces 13 101 12 [1,2,0,6,8,0,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259070⟩, True.intro⟩, True.intro⟩, step259071⟩, True.intro⟩, True.intro⟩, step259072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106134 : Forces 13 101 11 [1,2,0,6,8,0,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171350⟩, True.intro⟩, True.intro⟩, step171351⟩, True.intro⟩, True.intro⟩, step171352⟩, step171353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171354 : Forces 13 101 12 [1,2,0,6,8,0,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171355 : Forces 13 101 12 [1,2,11,6,8,0,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259073 : Forces 13 101 13 [1,2,0,6,8,11,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259074 : Forces 13 101 13 [1,2,12,6,8,11,7,0,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step259075 : Forces 13 101 13 [1,2,0,6,8,11,7,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351626 : Forces 13 101 14 [1,2,0,6,8,11,7,0,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351627 : Forces 13 101 14 [1,2,13,6,8,11,7,0,10,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step351628 : Forces 13 101 14 [1,2,0,6,8,11,7,13,10,12,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step259076 : Forces 13 101 13 [1,2,0,6,8,11,7,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step351626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171356 : Forces 13 101 12 [1,2,0,6,8,11,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259075⟩, True.intro⟩, step259076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259077 : Forces 13 101 13 [1,2,0,6,8,0,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259078 : Forces 13 101 13 [1,2,12,6,8,0,7,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step351629 : Forces 13 101 14 [1,2,0,6,8,12,7,11,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351630 : Forces 13 101 14 [1,2,13,6,8,12,7,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step351631 : Forces 13 101 14 [1,2,0,6,8,12,7,11,10,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step259079 : Forces 13 101 13 [1,2,0,6,8,12,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step351629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259080 : Forces 13 101 13 [1,2,0,6,8,0,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171357 : Forces 13 101 12 [1,2,0,6,8,0,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step259077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259078⟩, True.intro⟩, True.intro⟩, step259079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259081 : Forces 13 101 13 [1,2,0,6,8,0,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259082 : Forces 13 101 13 [1,2,12,6,8,0,7,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259083 : Forces 13 101 13 [1,2,0,6,8,12,7,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351632 : Forces 13 101 14 [1,2,0,6,8,0,7,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351633 : Forces 13 101 14 [1,2,13,6,8,0,7,12,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351634 : Forces 13 101 14 [1,2,0,6,8,13,7,12,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step259084 : Forces 13 101 13 [1,2,0,6,8,0,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step351632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351633⟩, True.intro⟩, True.intro⟩, step351634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171358 : Forces 13 101 12 [1,2,0,6,8,0,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step259081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259082⟩, True.intro⟩, True.intro⟩, step259083⟩, True.intro⟩, step259084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106135 : Forces 13 101 11 [1,2,0,6,8,0,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171355⟩, True.intro⟩, True.intro⟩, step171356⟩, True.intro⟩, step171357⟩, True.intro⟩, step171358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171359 : Forces 13 101 12 [1,2,0,6,8,0,7,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171360 : Forces 13 101 12 [1,2,11,6,8,0,7,0,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171361 : Forces 13 101 12 [1,2,0,6,8,11,7,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step259085 : Forces 13 101 13 [1,2,0,6,8,0,7,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259086 : Forces 13 101 13 [1,2,12,6,8,0,7,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259087 : Forces 13 101 13 [1,2,0,6,8,12,7,11,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step351635 : Forces 13 101 14 [1,2,0,6,8,0,7,11,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351636 : Forces 13 101 14 [1,2,13,6,8,0,7,11,12,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step351637 : Forces 13 101 14 [1,2,0,6,8,13,7,11,12,10,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step259088 : Forces 13 101 13 [1,2,0,6,8,0,7,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step351635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351636⟩, True.intro⟩, True.intro⟩, step351637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171362 : Forces 13 101 12 [1,2,0,6,8,0,7,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step259085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259086⟩, True.intro⟩, True.intro⟩, step259087⟩, True.intro⟩, True.intro⟩, step259088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259089 : Forces 13 101 13 [1,2,0,6,8,0,7,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259090 : Forces 13 101 13 [1,2,12,6,8,0,7,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259091 : Forces 13 101 13 [1,2,0,6,8,12,7,0,11,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259092 : Forces 13 101 13 [1,2,0,6,8,0,7,12,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171363 : Forces 13 101 12 [1,2,0,6,8,0,7,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step259089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259090⟩, True.intro⟩, True.intro⟩, step259091⟩, True.intro⟩, step259092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106136 : Forces 13 101 11 [1,2,0,6,8,0,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step171359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171360⟩, True.intro⟩, True.intro⟩, step171361⟩, True.intro⟩, step171362⟩, step171363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54939 : Forces 13 101 10 [1,2,0,6,8,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106132⟩, True.intro⟩, True.intro⟩, step106133⟩, True.intro⟩, step106134⟩, step106135⟩, step106136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24477 : Forces 13 101 9 [1,2,0,6,8,0,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54939
  decide +kernel

theorem step106137 : Forces 13 101 11 [1,2,0,6,0,8,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step106138 : Forces 13 101 11 [1,2,10,6,0,8,7,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step171364 : Forces 13 101 12 [1,2,0,6,10,8,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171365 : Forces 13 101 12 [1,2,11,6,10,8,7,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step171366 : Forces 13 101 12 [1,2,0,6,10,8,7,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259093 : Forces 13 101 13 [1,2,0,6,10,8,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259094 : Forces 13 101 13 [1,2,12,6,10,8,7,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step351638 : Forces 13 101 14 [1,2,0,6,10,8,7,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351639 : Forces 13 101 14 [1,2,13,6,10,8,7,12,11,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step351640 : Forces 13 101 14 [1,2,0,6,10,8,7,12,11,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step259095 : Forces 13 101 13 [1,2,0,6,10,8,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step351638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351641 : Forces 13 101 14 [1,2,0,6,10,8,7,0,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351642 : Forces 13 101 14 [1,2,13,6,10,8,7,0,11,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step351643 : Forces 13 101 14 [1,2,0,6,10,8,7,13,11,12,5,4] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step259096 : Forces 13 101 13 [1,2,0,6,10,8,7,0,11,12,5,4] [] Required := by
  refine splitGap ?_ step351641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171367 : Forces 13 101 12 [1,2,0,6,10,8,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259095⟩, True.intro⟩, step259096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171368 : Forces 13 101 12 [1,2,0,6,10,8,7,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106139 : Forces 13 101 11 [1,2,0,6,10,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171366⟩, step171367⟩, step171368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171369 : Forces 13 101 12 [1,2,0,6,0,8,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step171370 : Forces 13 101 12 [1,2,11,6,0,8,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step171371 : Forces 13 101 12 [1,2,0,6,11,8,7,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step259097 : Forces 13 101 13 [1,2,0,6,0,8,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259098 : Forces 13 101 13 [1,2,12,6,0,8,7,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step351644 : Forces 13 101 14 [1,2,0,6,12,8,7,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351645 : Forces 13 101 14 [1,2,13,6,12,8,7,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step351646 : Forces 13 101 14 [1,2,0,6,12,8,7,10,11,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259099 : Forces 13 101 13 [1,2,0,6,12,8,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step351644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259100 : Forces 13 101 13 [1,2,0,6,0,8,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171372 : Forces 13 101 12 [1,2,0,6,0,8,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step259097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259098⟩, True.intro⟩, step259099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259101 : Forces 13 101 13 [1,2,0,6,0,8,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259102 : Forces 13 101 13 [1,2,12,6,0,8,7,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259103 : Forces 13 101 13 [1,2,0,6,12,8,7,10,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351647 : Forces 13 101 14 [1,2,0,6,0,8,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step351648 : Forces 13 101 14 [1,2,13,6,0,8,7,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351649 : Forces 13 101 14 [1,2,0,6,13,8,7,10,12,11,5,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step259104 : Forces 13 101 13 [1,2,0,6,0,8,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351648⟩, True.intro⟩, step351649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171373 : Forces 13 101 12 [1,2,0,6,0,8,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259102⟩, True.intro⟩, step259103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106140 : Forces 13 101 11 [1,2,0,6,0,8,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171370⟩, True.intro⟩, step171371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171372⟩, step171373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171374 : Forces 13 101 12 [1,2,0,6,0,8,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step171375 : Forces 13 101 12 [1,2,11,6,0,8,7,0,10,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step259105 : Forces 13 101 13 [1,2,0,6,11,8,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259106 : Forces 13 101 13 [1,2,12,6,11,8,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step259107 : Forces 13 101 13 [1,2,0,6,11,8,7,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step259108 : Forces 13 101 13 [1,2,0,6,11,8,7,0,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171376 : Forces 13 101 12 [1,2,0,6,11,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259107⟩, True.intro⟩, step259108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259109 : Forces 13 101 13 [1,2,0,6,0,8,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259110 : Forces 13 101 13 [1,2,12,6,0,8,7,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step259111 : Forces 13 101 13 [1,2,0,6,12,8,7,11,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259112 : Forces 13 101 13 [1,2,0,6,0,8,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171377 : Forces 13 101 12 [1,2,0,6,0,8,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step259109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259110⟩, True.intro⟩, step259111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259113 : Forces 13 101 13 [1,2,0,6,0,8,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259114 : Forces 13 101 13 [1,2,12,6,0,8,7,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259115 : Forces 13 101 13 [1,2,0,6,12,8,7,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351650 : Forces 13 101 14 [1,2,0,6,0,8,7,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step351651 : Forces 13 101 14 [1,2,13,6,0,8,7,12,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351652 : Forces 13 101 14 [1,2,0,6,13,8,7,12,10,11,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step259116 : Forces 13 101 13 [1,2,0,6,0,8,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step351650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351651⟩, True.intro⟩, step351652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171378 : Forces 13 101 12 [1,2,0,6,0,8,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step259113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259114⟩, True.intro⟩, step259115⟩, True.intro⟩, True.intro⟩, step259116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106141 : Forces 13 101 11 [1,2,0,6,0,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171375⟩, True.intro⟩, step171376⟩, True.intro⟩, True.intro⟩, step171377⟩, True.intro⟩, step171378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106142 : Forces 13 101 11 [1,2,0,6,0,8,7,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54940 : Forces 13 101 10 [1,2,0,6,0,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106138⟩, True.intro⟩, step106139⟩, True.intro⟩, True.intro⟩, step106140⟩, step106141⟩, step106142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24478 : Forces 13 101 9 [1,2,0,6,0,8,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54940
  decide +kernel

theorem step106143 : Forces 13 101 11 [1,2,0,6,0,0,7,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106144 : Forces 13 101 11 [1,2,10,6,0,0,7,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step171379 : Forces 13 101 12 [1,2,0,6,10,0,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171380 : Forces 13 101 12 [1,2,11,6,10,0,7,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step259117 : Forces 13 101 13 [1,2,0,6,10,11,7,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259118 : Forces 13 101 13 [1,2,12,6,10,11,7,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259119 : Forces 13 101 13 [1,2,0,6,10,11,7,8,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259120 : Forces 13 101 13 [1,2,0,6,10,11,7,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171381 : Forces 13 101 12 [1,2,0,6,10,11,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step259117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259119⟩, step259120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259121 : Forces 13 101 13 [1,2,0,6,10,0,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259122 : Forces 13 101 13 [1,2,12,6,10,0,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259123 : Forces 13 101 13 [1,2,0,6,10,12,7,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259124 : Forces 13 101 13 [1,2,0,6,10,0,7,8,11,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171382 : Forces 13 101 12 [1,2,0,6,10,0,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259122⟩, True.intro⟩, True.intro⟩, step259123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171383 : Forces 13 101 12 [1,2,0,6,10,0,7,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106145 : Forces 13 101 11 [1,2,0,6,10,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171380⟩, True.intro⟩, True.intro⟩, step171381⟩, True.intro⟩, True.intro⟩, step171382⟩, step171383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171384 : Forces 13 101 12 [1,2,0,6,0,10,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step171385 : Forces 13 101 12 [1,2,11,6,0,10,7,8,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step171386 : Forces 13 101 12 [1,2,0,6,11,10,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259125 : Forces 13 101 13 [1,2,0,6,0,10,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259126 : Forces 13 101 13 [1,2,12,6,0,10,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step351653 : Forces 13 101 14 [1,2,0,6,12,10,7,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351654 : Forces 13 101 14 [1,2,13,6,12,10,7,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step351655 : Forces 13 101 14 [1,2,0,6,12,10,7,8,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step259127 : Forces 13 101 13 [1,2,0,6,12,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step351653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259128 : Forces 13 101 13 [1,2,0,6,0,10,7,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171387 : Forces 13 101 12 [1,2,0,6,0,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259126⟩, True.intro⟩, step259127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259129 : Forces 13 101 13 [1,2,0,6,0,10,7,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259130 : Forces 13 101 13 [1,2,12,6,0,10,7,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step351656 : Forces 13 101 14 [1,2,0,6,12,10,7,8,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351657 : Forces 13 101 14 [1,2,13,6,12,10,7,8,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351658 : Forces 13 101 14 [1,2,0,6,12,10,7,8,13,11,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step259131 : Forces 13 101 13 [1,2,0,6,12,10,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step351656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259132 : Forces 13 101 13 [1,2,0,6,0,10,7,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171388 : Forces 13 101 12 [1,2,0,6,0,10,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step259129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259130⟩, True.intro⟩, step259131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106146 : Forces 13 101 11 [1,2,0,6,0,10,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171385⟩, True.intro⟩, step171386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171387⟩, step171388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171389 : Forces 13 101 12 [1,2,0,6,0,0,7,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step171390 : Forces 13 101 12 [1,2,11,6,0,0,7,8,10,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step259133 : Forces 13 101 13 [1,2,0,6,11,0,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259134 : Forces 13 101 13 [1,2,12,6,11,0,7,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step351659 : Forces 13 101 14 [1,2,0,6,11,12,7,8,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351660 : Forces 13 101 14 [1,2,13,6,11,12,7,8,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step351661 : Forces 13 101 14 [1,2,0,6,11,12,7,8,10,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step259135 : Forces 13 101 13 [1,2,0,6,11,12,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step351659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259136 : Forces 13 101 13 [1,2,0,6,11,0,7,8,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171391 : Forces 13 101 12 [1,2,0,6,11,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259134⟩, True.intro⟩, True.intro⟩, step259135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171392 : Forces 13 101 12 [1,2,0,6,0,11,7,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171393 : Forces 13 101 12 [1,2,0,6,0,0,7,8,10,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106147 : Forces 13 101 11 [1,2,0,6,0,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step171389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171390⟩, True.intro⟩, step171391⟩, step171392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106148 : Forces 13 101 11 [1,2,0,6,0,0,7,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54941 : Forces 13 101 10 [1,2,0,6,0,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106144⟩, True.intro⟩, step106145⟩, step106146⟩, True.intro⟩, True.intro⟩, step106147⟩, step106148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24479 : Forces 13 101 9 [1,2,0,6,0,0,7,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54941
  decide +kernel

theorem step106149 : Forces 13 101 11 [1,2,0,6,0,0,7,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106150 : Forces 13 101 11 [1,2,10,6,0,0,7,0,8,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step171394 : Forces 13 101 12 [1,2,0,6,10,0,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171395 : Forces 13 101 12 [1,2,11,6,10,0,7,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step259137 : Forces 13 101 13 [1,2,0,6,10,11,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259138 : Forces 13 101 13 [1,2,12,6,10,11,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step259139 : Forces 13 101 13 [1,2,0,6,10,11,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259140 : Forces 13 101 13 [1,2,0,6,10,11,7,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171396 : Forces 13 101 12 [1,2,0,6,10,11,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259139⟩, True.intro⟩, step259140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259141 : Forces 13 101 13 [1,2,0,6,10,0,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259142 : Forces 13 101 13 [1,2,12,6,10,0,7,11,8,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259143 : Forces 13 101 13 [1,2,0,6,10,12,7,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259144 : Forces 13 101 13 [1,2,0,6,10,0,7,11,8,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171397 : Forces 13 101 12 [1,2,0,6,10,0,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259142⟩, True.intro⟩, True.intro⟩, step259143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171398 : Forces 13 101 12 [1,2,0,6,10,0,7,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106151 : Forces 13 101 11 [1,2,0,6,10,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171395⟩, True.intro⟩, True.intro⟩, step171396⟩, True.intro⟩, step171397⟩, True.intro⟩, step171398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171399 : Forces 13 101 12 [1,2,0,6,0,10,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step171400 : Forces 13 101 12 [1,2,11,6,0,10,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step171401 : Forces 13 101 12 [1,2,0,6,11,10,7,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259145 : Forces 13 101 13 [1,2,0,6,0,10,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259146 : Forces 13 101 13 [1,2,12,6,0,10,7,11,8,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259147 : Forces 13 101 13 [1,2,0,6,12,10,7,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259148 : Forces 13 101 13 [1,2,0,6,0,10,7,11,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171402 : Forces 13 101 12 [1,2,0,6,0,10,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259146⟩, True.intro⟩, step259147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259149 : Forces 13 101 13 [1,2,0,6,0,10,7,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259150 : Forces 13 101 13 [1,2,12,6,0,10,7,0,8,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259151 : Forces 13 101 13 [1,2,0,6,12,10,7,0,8,11,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step259152 : Forces 13 101 13 [1,2,0,6,0,10,7,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171403 : Forces 13 101 12 [1,2,0,6,0,10,7,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step259149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259150⟩, True.intro⟩, step259151⟩, True.intro⟩, True.intro⟩, step259152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106152 : Forces 13 101 11 [1,2,0,6,0,10,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171400⟩, True.intro⟩, step171401⟩, True.intro⟩, True.intro⟩, step171402⟩, True.intro⟩, step171403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171404 : Forces 13 101 12 [1,2,0,6,0,0,7,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step171405 : Forces 13 101 12 [1,2,11,6,0,0,7,10,8,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step171406 : Forces 13 101 12 [1,2,0,6,11,0,7,10,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171407 : Forces 13 101 12 [1,2,0,6,0,11,7,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171408 : Forces 13 101 12 [1,2,0,6,0,0,7,10,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step106153 : Forces 13 101 11 [1,2,0,6,0,0,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step171404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171405⟩, True.intro⟩, step171406⟩, step171407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171409 : Forces 13 101 12 [1,2,0,6,0,0,7,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step171410 : Forces 13 101 12 [1,2,11,6,0,0,7,0,8,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step259153 : Forces 13 101 13 [1,2,0,6,11,0,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259154 : Forces 13 101 13 [1,2,12,6,11,0,7,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259155 : Forces 13 101 13 [1,2,0,6,11,12,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259156 : Forces 13 101 13 [1,2,0,6,11,0,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171411 : Forces 13 101 12 [1,2,0,6,11,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step259153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259154⟩, True.intro⟩, True.intro⟩, step259155⟩, True.intro⟩, step259156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171412 : Forces 13 101 12 [1,2,0,6,0,11,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step171413 : Forces 13 101 12 [1,2,0,6,0,0,7,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106154 : Forces 13 101 11 [1,2,0,6,0,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step171409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171410⟩, True.intro⟩, step171411⟩, step171412⟩, True.intro⟩, step171413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54942 : Forces 13 101 10 [1,2,0,6,0,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106150⟩, True.intro⟩, step106151⟩, step106152⟩, True.intro⟩, step106153⟩, True.intro⟩, step106154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24480 : Forces 13 101 9 [1,2,0,6,0,0,7,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54942
  decide +kernel

theorem step106155 : Forces 13 101 11 [1,2,0,6,0,0,7,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106156 : Forces 13 101 11 [1,2,10,6,0,0,7,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step171414 : Forces 13 101 12 [1,2,0,6,10,0,7,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171415 : Forces 13 101 12 [1,2,11,6,10,0,7,0,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step259157 : Forces 13 101 13 [1,2,0,6,10,11,7,0,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step259158 : Forces 13 101 13 [1,2,12,6,10,11,7,0,0,8,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step405134 : Forces 13 101 15 [1,2,0,6,10,11,7,12,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405135 : Forces 13 101 15 [1,2,14,6,10,11,7,12,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405136 : Forces 13 101 15 [1,2,0,6,10,11,7,12,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step351662 : Forces 13 101 14 [1,2,0,6,10,11,7,12,0,8,5,4] [] Required := by
  refine splitGap ?_ step405134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259159 : Forces 13 101 13 [1,2,0,6,10,11,7,12,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351662
  decide +kernel

theorem step405137 : Forces 13 101 15 [1,2,0,6,10,11,7,0,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405138 : Forces 13 101 15 [1,2,14,6,10,11,7,0,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405139 : Forces 13 101 15 [1,2,0,6,10,11,7,14,12,8,5,4] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step351663 : Forces 13 101 14 [1,2,0,6,10,11,7,0,12,8,5,4] [] Required := by
  refine splitGap ?_ step405137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259160 : Forces 13 101 13 [1,2,0,6,10,11,7,0,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351663
  decide +kernel

theorem step171416 : Forces 13 101 12 [1,2,0,6,10,11,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step259157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259159⟩, step259160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259161 : Forces 13 101 13 [1,2,0,6,10,0,7,11,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259162 : Forces 13 101 13 [1,2,12,6,10,0,7,11,0,8,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step405140 : Forces 13 101 15 [1,2,0,6,10,12,7,11,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405141 : Forces 13 101 15 [1,2,14,6,10,12,7,11,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405142 : Forces 13 101 15 [1,2,0,6,10,12,7,11,14,8,5,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step351664 : Forces 13 101 14 [1,2,0,6,10,12,7,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step405140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259163 : Forces 13 101 13 [1,2,0,6,10,12,7,11,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351664
  decide +kernel

theorem step405143 : Forces 13 101 15 [1,2,0,6,10,0,7,11,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405144 : Forces 13 101 15 [1,2,14,6,10,0,7,11,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405145 : Forces 13 101 15 [1,2,0,6,10,14,7,11,12,8,5,4] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step351665 : Forces 13 101 14 [1,2,0,6,10,0,7,11,12,8,5,4] [] Required := by
  refine splitGap ?_ step405143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405144⟩, True.intro⟩, True.intro⟩, step405145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259164 : Forces 13 101 13 [1,2,0,6,10,0,7,11,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351665
  decide +kernel

theorem step171417 : Forces 13 101 12 [1,2,0,6,10,0,7,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step259161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259162⟩, True.intro⟩, True.intro⟩, step259163⟩, True.intro⟩, True.intro⟩, step259164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259165 : Forces 13 101 13 [1,2,0,6,10,0,7,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259166 : Forces 13 101 13 [1,2,12,6,10,0,7,0,11,8,5,4] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step259167 : Forces 13 101 13 [1,2,0,6,10,12,7,0,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step259168 : Forces 13 101 13 [1,2,0,6,10,0,7,12,11,8,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171418 : Forces 13 101 12 [1,2,0,6,10,0,7,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step259165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259166⟩, True.intro⟩, True.intro⟩, step259167⟩, True.intro⟩, step259168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106157 : Forces 13 101 11 [1,2,0,6,10,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step171414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171415⟩, True.intro⟩, True.intro⟩, step171416⟩, True.intro⟩, step171417⟩, step171418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106158 : Forces 13 101 11 [1,2,0,6,0,10,7,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step106159 : Forces 13 101 11 [1,2,0,6,0,0,7,10,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step171419 : Forces 13 101 12 [1,2,0,6,0,0,7,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step171420 : Forces 13 101 12 [1,2,11,6,0,0,7,0,10,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step171421 : Forces 13 101 12 [1,2,0,6,11,0,7,0,10,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171422 : Forces 13 101 12 [1,2,0,6,0,11,7,0,10,8,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step171423 : Forces 13 101 12 [1,2,0,6,0,0,7,11,10,8,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106160 : Forces 13 101 11 [1,2,0,6,0,0,7,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step171419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171420⟩, True.intro⟩, step171421⟩, step171422⟩, True.intro⟩, step171423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54943 : Forces 13 101 10 [1,2,0,6,0,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step106155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106156⟩, True.intro⟩, step106157⟩, step106158⟩, True.intro⟩, step106159⟩, step106160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24481 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step54943
  decide +kernel

theorem step11041 : Forces 13 101 8 [1,2,0,6,0,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24476⟩, True.intro⟩, step24477⟩, step24478⟩, True.intro⟩, step24479⟩, step24480⟩, step24481⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
