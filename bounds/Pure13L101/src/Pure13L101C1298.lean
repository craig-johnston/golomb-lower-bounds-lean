import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38058 : Forces 13 101 9 [1,5,0,4,7,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step38059 : Forces 13 101 9 [1,5,8,4,7,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step38060 : Forces 13 101 9 [1,5,0,4,7,8,3,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step38061 : Forces 13 101 9 [1,5,0,4,7,0,3,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step38062 : Forces 13 101 9 [1,5,0,4,7,0,3,0,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step38063 : Forces 13 101 9 [1,5,0,4,7,0,3,0,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8caa520e44831441882c518828c2),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step79911 : Forces 13 101 10 [1,5,0,4,7,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79912 : Forces 13 101 10 [1,5,9,4,7,0,3,0,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step79913 : Forces 13 101 10 [1,5,0,4,7,9,3,0,0,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(714,p 0x2a9a2420e),(714,p 0x2a4a52)] ?_
  decide +kernel

theorem step79914 : Forces 13 101 10 [1,5,0,4,7,0,3,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a0524e44831441882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step79915 : Forces 13 101 10 [1,5,0,4,7,0,3,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step311276 : Forces 13 101 13 [1,5,0,4,7,0,3,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311277 : Forces 13 101 13 [1,5,12,4,7,0,3,0,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311278 : Forces 13 101 13 [1,5,0,4,7,12,3,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step311279 : Forces 13 101 13 [1,5,0,4,7,0,3,12,0,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step382626 : Forces 13 101 14 [1,5,0,4,7,0,3,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382627 : Forces 13 101 14 [1,5,13,4,7,0,3,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421349 : Forces 13 101 15 [1,5,0,4,7,13,3,0,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421350 : Forces 13 101 15 [1,5,14,4,7,13,3,0,12,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421351 : Forces 13 101 15 [1,5,0,4,7,13,3,14,12,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step382628 : Forces 13 101 14 [1,5,0,4,7,13,3,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step421349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382629 : Forces 13 101 14 [1,5,0,4,7,0,3,13,12,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311280 : Forces 13 101 13 [1,5,0,4,7,0,3,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step382626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382627⟩, True.intro⟩, True.intro⟩, step382628⟩, True.intro⟩, step382629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218143 : Forces 13 101 12 [1,5,0,4,7,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step311276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311277⟩, True.intro⟩, True.intro⟩, step311278⟩, True.intro⟩, step311279⟩, step311280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140493 : Forces 13 101 11 [1,5,0,4,7,0,3,0,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step218143
  decide +kernel

theorem step79916 : Forces 13 101 10 [1,5,0,4,7,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140493
  decide +kernel

theorem step38064 : Forces 13 101 9 [1,5,0,4,7,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step79911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79912⟩, True.intro⟩, True.intro⟩, step79913⟩, True.intro⟩, step79914⟩, step79915⟩, step79916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17072 : Forces 13 101 8 [1,5,0,4,7,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step38058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38059⟩, True.intro⟩, True.intro⟩, step38060⟩, True.intro⟩, step38061⟩, step38062⟩, step38063⟩, step38064⟩, True.intro⟩
  decide +kernel

theorem step38065 : Forces 13 101 9 [1,5,0,4,0,7,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step38066 : Forces 13 101 9 [1,5,8,4,0,7,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x659655290712831120a40e51872883942),(530,p 0xcb2ca64a0e25061e3148),(455,p 0xcb2ca64a0e21061e3148),(530,p 0xcb2aa64a0e21061e3148),(379,p 0x6594d321071a2948)] ?_
  decide +kernel

theorem step38067 : Forces 13 101 9 [1,5,0,4,8,7,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step38068 : Forces 13 101 9 [1,5,0,4,0,7,3,8,0,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x65964a4a0524e25262239482c418820c2),(263,p 0x65954a4a04a4e252622394824418820c2),(790,p 0x32caa4a5025271e314824418820c2),(526,p 0xcaa4a52),(790,p 0x325294)] ?_
  decide +kernel

theorem step38069 : Forces 13 101 9 [1,5,0,4,0,7,3,0,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step79917 : Forces 13 101 10 [1,5,0,4,0,7,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79918 : Forces 13 101 10 [1,5,9,4,0,7,3,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step79919 : Forces 13 101 10 [1,5,0,4,9,7,3,0,0,8,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step79920 : Forces 13 101 10 [1,5,0,4,0,7,3,9,0,8,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e25262239482c418820c2),(769,p 0x19316a2a4a5025271e314824418820c2),(1154,p 0x62d6)] ?_
  decide +kernel

theorem step79921 : Forces 13 101 10 [1,5,0,4,0,7,3,0,9,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step311281 : Forces 13 101 13 [1,5,0,4,0,7,3,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311282 : Forces 13 101 13 [1,5,12,4,0,7,3,0,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311283 : Forces 13 101 13 [1,5,0,4,12,7,3,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step382630 : Forces 13 101 14 [1,5,0,4,0,7,3,12,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382631 : Forces 13 101 14 [1,5,13,4,0,7,3,12,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382632 : Forces 13 101 14 [1,5,0,4,13,7,3,12,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step382633 : Forces 13 101 14 [1,5,0,4,0,7,3,12,13,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step311284 : Forces 13 101 13 [1,5,0,4,0,7,3,12,0,8,9,2] [] Required := by
  refine splitGap ?_ step382630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382631⟩, True.intro⟩, step382632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311285 : Forces 13 101 13 [1,5,0,4,0,7,3,0,12,8,9,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step218144 : Forces 13 101 12 [1,5,0,4,0,7,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step311281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311282⟩, True.intro⟩, step311283⟩, True.intro⟩, True.intro⟩, step311284⟩, step311285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140494 : Forces 13 101 11 [1,5,0,4,0,7,3,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218144
  decide +kernel

theorem step79922 : Forces 13 101 10 [1,5,0,4,0,7,3,0,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step140494
  decide +kernel

theorem step38070 : Forces 13 101 9 [1,5,0,4,0,7,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79918⟩, True.intro⟩, step79919⟩, True.intro⟩, True.intro⟩, step79920⟩, step79921⟩, True.intro⟩, step79922⟩, True.intro⟩
  decide +kernel

theorem step38071 : Forces 13 101 9 [1,5,0,4,0,7,3,0,0,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step17073 : Forces 13 101 8 [1,5,0,4,0,7,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step38065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38066⟩, True.intro⟩, step38067⟩, True.intro⟩, True.intro⟩, step38068⟩, step38069⟩, step38070⟩, step38071⟩, True.intro⟩
  decide +kernel

theorem step38072 : Forces 13 101 9 [1,5,0,4,0,0,3,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step38073 : Forces 13 101 9 [1,5,8,4,0,0,3,7,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step38074 : Forces 13 101 9 [1,5,0,4,8,0,3,7,0,0,0,2] [] Required := by
  refine priced 10000 [(278,p 0x65964c4a05a4e4c831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2),(278,p 0x65964a4a0524e44831439882c518828c2),(278,p 0x325294),(1944,p 0x5ad6)] ?_
  decide +kernel

theorem step38075 : Forces 13 101 9 [1,5,0,4,0,8,3,7,0,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x65964a4a0524e25262239482c418820c2),(263,p 0x65954a4a04a4e252622394824418820c2),(790,p 0x32caa4a5025271e314824418820c2),(526,p 0xcaa4a52),(790,p 0x325294)] ?_
  decide +kernel

theorem step38076 : Forces 13 101 9 [1,5,0,4,0,0,3,7,8,0,0,2] [] Required := by
  refine priced 9999 [(474,p 0x659314918a40c51caa6414834518828c2),(219,p 0x659314918a40c51c9a239482c518828c2),(110,p 0x32c94a48a52099a294824418820c2),(657,p 0x64a528796294824318818c2),(1314,p 0x5ad6)] ?_
  decide +kernel

theorem step79923 : Forces 13 101 10 [1,5,0,4,0,0,3,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79924 : Forces 13 101 10 [1,5,9,4,0,0,3,7,0,8,0,2] [] Required := by
  refine priced 10000 [(161,p 0x3262d464a4a0524e4d11ca40a51852882942),(323,p 0x3262d464a4a0524e44f14a40a51852882942),(806,p 0x64c5a8a94940949c89e2948),(968,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step79925 : Forces 13 101 10 [1,5,0,4,9,0,3,7,0,8,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step79926 : Forces 13 101 10 [1,5,0,4,0,9,3,7,0,8,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e25262239482c418820c2),(769,p 0x19316a2a4a5025271e314824418820c2),(1154,p 0x62d6)] ?_
  decide +kernel

theorem step79927 : Forces 13 101 10 [1,5,0,4,0,0,3,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step311286 : Forces 13 101 13 [1,5,0,4,0,0,3,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311287 : Forces 13 101 13 [1,5,12,4,0,0,3,7,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382634 : Forces 13 101 14 [1,5,0,4,12,0,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382635 : Forces 13 101 14 [1,5,13,4,12,0,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382636 : Forces 13 101 14 [1,5,0,4,12,13,3,7,0,8,9,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step382637 : Forces 13 101 14 [1,5,0,4,12,0,3,7,13,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311288 : Forces 13 101 13 [1,5,0,4,12,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step382634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382635⟩, True.intro⟩, True.intro⟩, step382636⟩, True.intro⟩, True.intro⟩, step382637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382638 : Forces 13 101 14 [1,5,0,4,0,12,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382639 : Forces 13 101 14 [1,5,13,4,0,12,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382640 : Forces 13 101 14 [1,5,0,4,13,12,3,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step382641 : Forces 13 101 14 [1,5,0,4,0,12,3,7,13,8,9,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step311289 : Forces 13 101 13 [1,5,0,4,0,12,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step382638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382639⟩, True.intro⟩, step382640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311290 : Forces 13 101 13 [1,5,0,4,0,0,3,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step218145 : Forces 13 101 12 [1,5,0,4,0,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step311286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311287⟩, True.intro⟩, step311288⟩, step311289⟩, True.intro⟩, True.intro⟩, step311290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140495 : Forces 13 101 11 [1,5,0,4,0,0,3,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218145
  decide +kernel

theorem step79928 : Forces 13 101 10 [1,5,0,4,0,0,3,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step140495
  decide +kernel

theorem step38077 : Forces 13 101 9 [1,5,0,4,0,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step79923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79924⟩, True.intro⟩, step79925⟩, step79926⟩, True.intro⟩, True.intro⟩, step79927⟩, True.intro⟩, step79928⟩, True.intro⟩
  decide +kernel

theorem step38078 : Forces 13 101 9 [1,5,0,4,0,0,3,7,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17074 : Forces 13 101 8 [1,5,0,4,0,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step38072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38073⟩, True.intro⟩, step38074⟩, step38075⟩, True.intro⟩, True.intro⟩, step38076⟩, step38077⟩, step38078⟩, True.intro⟩
  decide +kernel

theorem step38079 : Forces 13 101 9 [1,5,0,4,0,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38080 : Forces 13 101 9 [1,5,8,4,0,0,3,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step38081 : Forces 13 101 9 [1,5,0,4,8,0,3,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step38082 : Forces 13 101 9 [1,5,0,4,0,8,3,0,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step38083 : Forces 13 101 9 [1,5,0,4,0,0,3,8,7,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314918a40c51caa6414834518828c2),(1,p 0x659314914a40a51c9a239482c518828c2),(1,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step38084 : Forces 13 101 9 [1,5,0,4,0,0,3,0,7,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79929 : Forces 13 101 10 [1,5,0,4,0,0,3,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79930 : Forces 13 101 10 [1,5,9,4,0,0,3,0,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step218146 : Forces 13 101 12 [1,5,0,4,9,0,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218147 : Forces 13 101 12 [1,5,11,4,9,0,3,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step218148 : Forces 13 101 12 [1,5,0,4,9,11,3,0,7,0,8,2] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step218149 : Forces 13 101 12 [1,5,0,4,9,0,3,11,7,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step311291 : Forces 13 101 13 [1,5,0,4,9,0,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311292 : Forces 13 101 13 [1,5,12,4,9,0,3,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step311293 : Forces 13 101 13 [1,5,0,4,9,12,3,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step311294 : Forces 13 101 13 [1,5,0,4,9,0,3,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218150 : Forces 13 101 12 [1,5,0,4,9,0,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step311291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311292⟩, True.intro⟩, True.intro⟩, step311293⟩, True.intro⟩, step311294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140496 : Forces 13 101 11 [1,5,0,4,9,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step218146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218147⟩, True.intro⟩, True.intro⟩, step218148⟩, True.intro⟩, step218149⟩, True.intro⟩, step218150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79931 : Forces 13 101 10 [1,5,0,4,9,0,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140496
  decide +kernel

theorem step79932 : Forces 13 101 10 [1,5,0,4,0,9,3,0,7,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step218151 : Forces 13 101 12 [1,5,0,4,0,0,3,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step218152 : Forces 13 101 12 [1,5,11,4,0,0,3,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step218153 : Forces 13 101 12 [1,5,0,4,11,0,3,9,7,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step382642 : Forces 13 101 14 [1,5,0,4,0,11,3,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382643 : Forces 13 101 14 [1,5,13,4,0,11,3,9,7,0,8,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step382644 : Forces 13 101 14 [1,5,0,4,13,11,3,9,7,0,8,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step382645 : Forces 13 101 14 [1,5,0,4,0,11,3,9,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step311295 : Forces 13 101 13 [1,5,0,4,0,11,3,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step382642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382643⟩, True.intro⟩, step382644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218154 : Forces 13 101 12 [1,5,0,4,0,11,3,9,7,0,8,2] [] Required := by
  refine advance 6 8 ?_ step311295
  decide +kernel

theorem step218155 : Forces 13 101 12 [1,5,0,4,0,0,3,9,7,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step140497 : Forces 13 101 11 [1,5,0,4,0,0,3,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step218151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218152⟩, True.intro⟩, step218153⟩, step218154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79933 : Forces 13 101 10 [1,5,0,4,0,0,3,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140497
  decide +kernel

theorem step79934 : Forces 13 101 10 [1,5,0,4,0,0,3,0,7,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step38085 : Forces 13 101 9 [1,5,0,4,0,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step79929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79930⟩, True.intro⟩, step79931⟩, step79932⟩, True.intro⟩, step79933⟩, True.intro⟩, step79934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17075 : Forces 13 101 8 [1,5,0,4,0,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step38079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38080⟩, True.intro⟩, step38081⟩, step38082⟩, True.intro⟩, step38083⟩, True.intro⟩, step38084⟩, step38085⟩, True.intro⟩
  decide +kernel

end Pure13L101
