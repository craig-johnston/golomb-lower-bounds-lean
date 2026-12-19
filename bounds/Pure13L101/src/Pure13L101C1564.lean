import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42174 : Forces 13 101 9 [1,0,0,4,0,7,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step148995 : Forces 13 101 11 [1,8,0,4,0,7,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step227154 : Forces 13 101 12 [1,8,10,4,0,7,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step227155 : Forces 13 101 12 [1,8,10,4,11,7,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step320333 : Forces 13 101 13 [1,8,10,4,0,7,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step320334 : Forces 13 101 13 [1,8,10,4,12,7,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320335 : Forces 13 101 13 [1,8,10,4,0,7,6,11,12,0,3,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step320336 : Forces 13 101 13 [1,8,10,4,0,7,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227156 : Forces 13 101 12 [1,8,10,4,0,7,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step320333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320335⟩, step320336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320337 : Forces 13 101 13 [1,8,10,4,0,7,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320338 : Forces 13 101 13 [1,8,10,4,12,7,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320339 : Forces 13 101 13 [1,8,10,4,0,7,6,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step320340 : Forces 13 101 13 [1,8,10,4,0,7,6,0,11,12,3,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step227157 : Forces 13 101 12 [1,8,10,4,0,7,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320338⟩, True.intro⟩, True.intro⟩, step320339⟩, True.intro⟩, step320340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227158 : Forces 13 101 12 [1,8,10,4,0,7,6,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148996 : Forces 13 101 11 [1,8,10,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227155⟩, True.intro⟩, True.intro⟩, step227156⟩, step227157⟩, step227158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227159 : Forces 13 101 12 [1,8,0,4,10,7,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227160 : Forces 13 101 12 [1,8,11,4,10,7,6,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step227161 : Forces 13 101 12 [1,8,0,4,10,7,6,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step320341 : Forces 13 101 13 [1,8,0,4,10,7,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320342 : Forces 13 101 13 [1,8,12,4,10,7,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step320343 : Forces 13 101 13 [1,8,0,4,10,7,6,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step320344 : Forces 13 101 13 [1,8,0,4,10,7,6,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step227162 : Forces 13 101 12 [1,8,0,4,10,7,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320343⟩, True.intro⟩, step320344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227163 : Forces 13 101 12 [1,8,0,4,10,7,6,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148997 : Forces 13 101 11 [1,8,0,4,10,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227161⟩, step227162⟩, step227163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227164 : Forces 13 101 12 [1,8,0,4,0,7,6,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227165 : Forces 13 101 12 [1,8,11,4,0,7,6,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step320345 : Forces 13 101 13 [1,8,0,4,11,7,6,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320346 : Forces 13 101 13 [1,8,12,4,11,7,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320347 : Forces 13 101 13 [1,8,0,4,11,7,6,10,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step320348 : Forces 13 101 13 [1,8,0,4,11,7,6,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227166 : Forces 13 101 12 [1,8,0,4,11,7,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step320345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320347⟩, step320348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320349 : Forces 13 101 13 [1,8,0,4,0,7,6,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320350 : Forces 13 101 13 [1,8,12,4,0,7,6,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step320351 : Forces 13 101 13 [1,8,0,4,12,7,6,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320352 : Forces 13 101 13 [1,8,0,4,0,7,6,10,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step227167 : Forces 13 101 12 [1,8,0,4,0,7,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step320349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320350⟩, True.intro⟩, step320351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227168 : Forces 13 101 12 [1,8,0,4,0,7,6,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148998 : Forces 13 101 11 [1,8,0,4,0,7,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227165⟩, True.intro⟩, step227166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227167⟩, step227168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227169 : Forces 13 101 12 [1,8,0,4,0,7,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320353 : Forces 13 101 13 [1,8,11,4,0,7,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320354 : Forces 13 101 13 [1,8,11,4,12,7,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step425156 : Forces 13 101 15 [1,8,11,4,0,7,6,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step425157 : Forces 13 101 15 [1,8,11,4,14,7,6,12,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425158 : Forces 13 101 15 [1,8,11,4,0,7,6,12,10,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step388677 : Forces 13 101 14 [1,8,11,4,0,7,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320355 : Forces 13 101 13 [1,8,11,4,0,7,6,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step388677
  decide +kernel

theorem step320356 : Forces 13 101 13 [1,8,11,4,0,7,6,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227170 : Forces 13 101 12 [1,8,11,4,0,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step320353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320354⟩, True.intro⟩, True.intro⟩, step320355⟩, True.intro⟩, step320356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320357 : Forces 13 101 13 [1,8,0,4,11,7,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320358 : Forces 13 101 13 [1,8,12,4,11,7,6,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step320359 : Forces 13 101 13 [1,8,0,4,11,7,6,12,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step320360 : Forces 13 101 13 [1,8,0,4,11,7,6,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227171 : Forces 13 101 12 [1,8,0,4,11,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step320357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320359⟩, True.intro⟩, step320360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320361 : Forces 13 101 13 [1,8,0,4,0,7,6,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320362 : Forces 13 101 13 [1,8,12,4,0,7,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425159 : Forces 13 101 15 [1,8,0,4,12,7,6,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425160 : Forces 13 101 15 [1,8,14,4,12,7,6,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step425161 : Forces 13 101 15 [1,8,0,4,12,7,6,11,10,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step388678 : Forces 13 101 14 [1,8,0,4,12,7,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step425159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320363 : Forces 13 101 13 [1,8,0,4,12,7,6,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step388678
  decide +kernel

theorem step320364 : Forces 13 101 13 [1,8,0,4,0,7,6,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227172 : Forces 13 101 12 [1,8,0,4,0,7,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step320361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320362⟩, True.intro⟩, step320363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320365 : Forces 13 101 13 [1,8,0,4,0,7,6,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320366 : Forces 13 101 13 [1,8,12,4,0,7,6,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320367 : Forces 13 101 13 [1,8,0,4,12,7,6,0,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step441809 : Forces 13 101 16 [1,8,0,4,0,7,6,12,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441810 : Forces 13 101 16 [1,8,15,4,0,7,6,12,10,11,3,2] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step441811 : Forces 13 101 16 [1,8,0,4,15,7,6,12,10,11,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step425162 : Forces 13 101 15 [1,8,0,4,0,7,6,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step441809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441810⟩, True.intro⟩, step441811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388679 : Forces 13 101 14 [1,8,0,4,0,7,6,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425162
  decide +kernel

theorem step320368 : Forces 13 101 13 [1,8,0,4,0,7,6,12,10,11,3,2] [] Required := by
  refine advance 5 7 ?_ step388679
  decide +kernel

theorem step227173 : Forces 13 101 12 [1,8,0,4,0,7,6,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step320365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320366⟩, True.intro⟩, step320367⟩, True.intro⟩, True.intro⟩, step320368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148999 : Forces 13 101 11 [1,8,0,4,0,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227170⟩, True.intro⟩, step227171⟩, True.intro⟩, True.intro⟩, step227172⟩, True.intro⟩, step227173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149000 : Forces 13 101 11 [1,8,0,4,0,7,6,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87210 : Forces 13 101 10 [1,8,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148996⟩, True.intro⟩, step148997⟩, True.intro⟩, True.intro⟩, step148998⟩, step148999⟩, step149000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42175 : Forces 13 101 9 [1,8,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87210
  decide +kernel

theorem step87211 : Forces 13 101 10 [1,0,8,4,0,7,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step87212 : Forces 13 101 10 [1,9,8,4,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c62902946),(1,p 0x32aa6420e21061a3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step87213 : Forces 13 101 10 [1,0,8,4,9,7,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step149001 : Forces 13 101 11 [1,0,8,4,0,7,6,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149002 : Forces 13 101 11 [1,10,8,4,0,7,6,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step149003 : Forces 13 101 11 [1,0,8,4,10,7,6,9,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step149004 : Forces 13 101 11 [1,0,8,4,0,7,6,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step149005 : Forces 13 101 11 [1,0,8,4,0,7,6,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87214 : Forces 13 101 10 [1,0,8,4,0,7,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149002⟩, True.intro⟩, True.intro⟩, step149003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149004⟩, step149005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87215 : Forces 13 101 10 [1,0,8,4,0,7,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87216 : Forces 13 101 10 [1,0,8,4,0,7,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42176 : Forces 13 101 9 [1,0,8,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87212⟩, True.intro⟩, True.intro⟩, step87213⟩, True.intro⟩, True.intro⟩, step87214⟩, step87215⟩, step87216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42177 : Forces 13 101 9 [1,0,0,4,8,7,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step87217 : Forces 13 101 10 [1,0,0,4,0,7,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step227174 : Forces 13 101 12 [1,9,0,4,0,7,6,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227175 : Forces 13 101 12 [1,9,11,4,0,7,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step320369 : Forces 13 101 13 [1,9,0,4,11,7,6,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320370 : Forces 13 101 13 [1,9,12,4,11,7,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step320371 : Forces 13 101 13 [1,9,0,4,11,7,6,8,12,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a48c520528e34518828c2),(333,p 0x64c5245a9034518828c2)] ?_
  decide +kernel

theorem step320372 : Forces 13 101 13 [1,9,0,4,11,7,6,8,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227176 : Forces 13 101 12 [1,9,0,4,11,7,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step320369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320371⟩, step320372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320373 : Forces 13 101 13 [1,9,0,4,0,7,6,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320374 : Forces 13 101 13 [1,9,12,4,0,7,6,8,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step320375 : Forces 13 101 13 [1,9,0,4,12,7,6,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step320376 : Forces 13 101 13 [1,9,0,4,0,7,6,8,11,12,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227177 : Forces 13 101 12 [1,9,0,4,0,7,6,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step320373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320374⟩, True.intro⟩, step320375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227178 : Forces 13 101 12 [1,9,0,4,0,7,6,8,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step149006 : Forces 13 101 11 [1,9,0,4,0,7,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step227174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227175⟩, True.intro⟩, step227176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227177⟩, step227178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87218 : Forces 13 101 10 [1,9,0,4,0,7,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149006
  decide +kernel

theorem step87219 : Forces 13 101 10 [1,0,9,4,0,7,6,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step87220 : Forces 13 101 10 [1,0,0,4,9,7,6,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step149007 : Forces 13 101 11 [1,0,0,4,0,7,6,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320377 : Forces 13 101 13 [1,10,0,4,0,7,6,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320378 : Forces 13 101 13 [1,10,12,4,0,7,6,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step320379 : Forces 13 101 13 [1,10,0,4,12,7,6,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step320380 : Forces 13 101 13 [1,10,0,4,0,7,6,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227179 : Forces 13 101 12 [1,10,0,4,0,7,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step320377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320378⟩, True.intro⟩, step320379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149008 : Forces 13 101 11 [1,10,0,4,0,7,6,8,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227179
  decide +kernel

theorem step149009 : Forces 13 101 11 [1,0,10,4,0,7,6,8,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step149010 : Forces 13 101 11 [1,0,0,4,10,7,6,8,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step149011 : Forces 13 101 11 [1,0,0,4,0,7,6,8,9,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87221 : Forces 13 101 10 [1,0,0,4,0,7,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step149007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149008⟩, step149009⟩, True.intro⟩, step149010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87222 : Forces 13 101 10 [1,0,0,4,0,7,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42178 : Forces 13 101 9 [1,0,0,4,0,7,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87218⟩, step87219⟩, True.intro⟩, step87220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87221⟩, step87222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87223 : Forces 13 101 10 [1,0,0,4,0,7,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step227180 : Forces 13 101 12 [1,9,0,4,0,7,6,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320381 : Forces 13 101 13 [1,9,11,4,0,7,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320382 : Forces 13 101 13 [1,9,11,4,12,7,6,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step320383 : Forces 13 101 13 [1,9,11,4,0,7,6,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step320384 : Forces 13 101 13 [1,9,11,4,0,7,6,0,8,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227181 : Forces 13 101 12 [1,9,11,4,0,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step320381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320382⟩, True.intro⟩, True.intro⟩, step320383⟩, True.intro⟩, step320384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320385 : Forces 13 101 13 [1,9,0,4,11,7,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320386 : Forces 13 101 13 [1,9,12,4,11,7,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step320387 : Forces 13 101 13 [1,9,0,4,11,7,6,12,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step320388 : Forces 13 101 13 [1,9,0,4,11,7,6,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227182 : Forces 13 101 12 [1,9,0,4,11,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step320385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320387⟩, True.intro⟩, step320388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320389 : Forces 13 101 13 [1,9,0,4,0,7,6,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320390 : Forces 13 101 13 [1,9,12,4,0,7,6,11,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step320391 : Forces 13 101 13 [1,9,0,4,12,7,6,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step320392 : Forces 13 101 13 [1,9,0,4,0,7,6,11,8,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227183 : Forces 13 101 12 [1,9,0,4,0,7,6,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step320389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320390⟩, True.intro⟩, step320391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320393 : Forces 13 101 13 [1,9,0,4,0,7,6,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320394 : Forces 13 101 13 [1,9,12,4,0,7,6,0,8,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320395 : Forces 13 101 13 [1,9,0,4,12,7,6,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320396 : Forces 13 101 13 [1,9,0,4,0,7,6,12,8,11,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227184 : Forces 13 101 12 [1,9,0,4,0,7,6,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step320393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320394⟩, True.intro⟩, step320395⟩, True.intro⟩, True.intro⟩, step320396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149012 : Forces 13 101 11 [1,9,0,4,0,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step227180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227181⟩, True.intro⟩, step227182⟩, True.intro⟩, True.intro⟩, step227183⟩, True.intro⟩, step227184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87224 : Forces 13 101 10 [1,9,0,4,0,7,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149012
  decide +kernel

theorem step87225 : Forces 13 101 10 [1,0,9,4,0,7,6,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step87226 : Forces 13 101 10 [1,0,0,4,9,7,6,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step149013 : Forces 13 101 11 [1,0,0,4,0,7,6,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320397 : Forces 13 101 13 [1,10,0,4,0,7,6,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320398 : Forces 13 101 13 [1,10,12,4,0,7,6,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step320399 : Forces 13 101 13 [1,10,0,4,12,7,6,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step320400 : Forces 13 101 13 [1,10,0,4,0,7,6,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227185 : Forces 13 101 12 [1,10,0,4,0,7,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step320397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320398⟩, True.intro⟩, step320399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149014 : Forces 13 101 11 [1,10,0,4,0,7,6,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227185
  decide +kernel

theorem step149015 : Forces 13 101 11 [1,0,10,4,0,7,6,9,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e394814a3122082)] ?_
  decide +kernel

theorem step149016 : Forces 13 101 11 [1,0,0,4,10,7,6,9,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step149017 : Forces 13 101 11 [1,0,0,4,0,7,6,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87227 : Forces 13 101 10 [1,0,0,4,0,7,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step149013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149014⟩, step149015⟩, True.intro⟩, step149016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87228 : Forces 13 101 10 [1,0,0,4,0,7,6,0,8,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3c72904922082)] ?_
  decide +kernel

theorem step42179 : Forces 13 101 9 [1,0,0,4,0,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87224⟩, step87225⟩, True.intro⟩, step87226⟩, True.intro⟩, True.intro⟩, step87227⟩, True.intro⟩, step87228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42180 : Forces 13 101 9 [1,0,0,4,0,7,6,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19102 : Forces 13 101 8 [1,0,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42175⟩, step42176⟩, True.intro⟩, step42177⟩, True.intro⟩, True.intro⟩, step42178⟩, step42179⟩, step42180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42181 : Forces 13 101 9 [1,0,0,4,0,0,6,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step149018 : Forces 13 101 11 [1,8,0,4,0,0,6,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step149019 : Forces 13 101 11 [1,8,10,4,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step227186 : Forces 13 101 12 [1,8,0,4,10,0,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step320401 : Forces 13 101 13 [1,8,11,4,10,0,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step320402 : Forces 13 101 13 [1,8,11,4,10,12,6,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step320403 : Forces 13 101 13 [1,8,11,4,10,0,6,7,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step320404 : Forces 13 101 13 [1,8,11,4,10,0,6,7,0,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227187 : Forces 13 101 12 [1,8,11,4,10,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step320401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320402⟩, True.intro⟩, True.intro⟩, step320403⟩, step320404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320405 : Forces 13 101 13 [1,8,0,4,10,11,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320406 : Forces 13 101 13 [1,8,12,4,10,11,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step320407 : Forces 13 101 13 [1,8,0,4,10,11,6,7,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320408 : Forces 13 101 13 [1,8,0,4,10,11,6,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227188 : Forces 13 101 12 [1,8,0,4,10,11,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step320405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320407⟩, step320408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320409 : Forces 13 101 13 [1,8,0,4,10,0,6,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320410 : Forces 13 101 13 [1,8,12,4,10,0,6,7,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step320411 : Forces 13 101 13 [1,8,0,4,10,12,6,7,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step320412 : Forces 13 101 13 [1,8,0,4,10,0,6,7,11,12,3,2] [] Required := by
  refine priced 20 [(2,p 0x44831439882c518828c2),(1,p 0x631820c6),(3,p 0x318c)] ?_
  decide +kernel

theorem step227189 : Forces 13 101 12 [1,8,0,4,10,0,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step320409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320410⟩, True.intro⟩, True.intro⟩, step320411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227190 : Forces 13 101 12 [1,8,0,4,10,0,6,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149020 : Forces 13 101 11 [1,8,0,4,10,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step227186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227187⟩, True.intro⟩, True.intro⟩, step227188⟩, True.intro⟩, True.intro⟩, step227189⟩, step227190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227191 : Forces 13 101 12 [1,8,0,4,0,10,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227192 : Forces 13 101 12 [1,8,11,4,0,10,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step320413 : Forces 13 101 13 [1,8,0,4,11,10,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320414 : Forces 13 101 13 [1,8,12,4,11,10,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step320415 : Forces 13 101 13 [1,8,0,4,11,10,6,7,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320416 : Forces 13 101 13 [1,8,0,4,11,10,6,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227193 : Forces 13 101 12 [1,8,0,4,11,10,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step320413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320415⟩, step320416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320417 : Forces 13 101 13 [1,8,0,4,0,10,6,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320418 : Forces 13 101 13 [1,8,12,4,0,10,6,7,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step320419 : Forces 13 101 13 [1,8,0,4,12,10,6,7,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step320420 : Forces 13 101 13 [1,8,0,4,0,10,6,7,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step227194 : Forces 13 101 12 [1,8,0,4,0,10,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step320417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320418⟩, True.intro⟩, step320419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227195 : Forces 13 101 12 [1,8,0,4,0,10,6,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149021 : Forces 13 101 11 [1,8,0,4,0,10,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step227191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227192⟩, True.intro⟩, step227193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227194⟩, step227195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227196 : Forces 13 101 12 [1,8,0,4,0,0,6,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227197 : Forces 13 101 12 [1,8,11,4,0,0,6,7,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320421 : Forces 13 101 13 [1,8,0,4,11,0,6,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step425163 : Forces 13 101 15 [1,8,12,4,11,0,6,7,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425164 : Forces 13 101 15 [1,8,12,4,11,14,6,7,10,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step425165 : Forces 13 101 15 [1,8,12,4,11,0,6,7,10,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step388680 : Forces 13 101 14 [1,8,12,4,11,0,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step425163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320422 : Forces 13 101 13 [1,8,12,4,11,0,6,7,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step388680
  decide +kernel

theorem step320423 : Forces 13 101 13 [1,8,0,4,11,12,6,7,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step320424 : Forces 13 101 13 [1,8,0,4,11,0,6,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227198 : Forces 13 101 12 [1,8,0,4,11,0,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step320421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320422⟩, True.intro⟩, True.intro⟩, step320423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227199 : Forces 13 101 12 [1,8,0,4,0,11,6,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step227200 : Forces 13 101 12 [1,8,0,4,0,0,6,7,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149022 : Forces 13 101 11 [1,8,0,4,0,0,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step227196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227197⟩, True.intro⟩, step227198⟩, step227199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149023 : Forces 13 101 11 [1,8,0,4,0,0,6,7,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87229 : Forces 13 101 10 [1,8,0,4,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step149018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149019⟩, True.intro⟩, step149020⟩, step149021⟩, True.intro⟩, True.intro⟩, step149022⟩, step149023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42182 : Forces 13 101 9 [1,8,0,4,0,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87229
  decide +kernel

theorem step87230 : Forces 13 101 10 [1,0,8,4,0,0,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step87231 : Forces 13 101 10 [1,9,8,4,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32992940949c89a2948),(1,p 0x32992940949c8962948),(1,p 0x194c94a07962948),(1,p 0x2529162948)] ?_
  decide +kernel

theorem step87232 : Forces 13 101 10 [1,0,8,4,9,0,6,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step149024 : Forces 13 101 11 [1,0,8,4,0,9,6,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149025 : Forces 13 101 11 [1,10,8,4,0,9,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step149026 : Forces 13 101 11 [1,0,8,4,10,9,6,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step227201 : Forces 13 101 12 [1,0,8,4,0,9,6,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227202 : Forces 13 101 12 [1,11,8,4,0,9,6,7,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step227203 : Forces 13 101 12 [1,0,8,4,11,9,6,7,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step227204 : Forces 13 101 12 [1,0,8,4,0,9,6,7,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step149027 : Forces 13 101 11 [1,0,8,4,0,9,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step227201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227202⟩, True.intro⟩, True.intro⟩, step227203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149028 : Forces 13 101 11 [1,0,8,4,0,9,6,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87233 : Forces 13 101 10 [1,0,8,4,0,9,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step149024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149025⟩, True.intro⟩, True.intro⟩, step149026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149027⟩, step149028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149029 : Forces 13 101 11 [1,0,8,4,0,0,6,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149030 : Forces 13 101 11 [1,10,8,4,0,0,6,7,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step149031 : Forces 13 101 11 [1,0,8,4,10,0,6,7,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step149032 : Forces 13 101 11 [1,0,8,4,0,10,6,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step149033 : Forces 13 101 11 [1,0,8,4,0,0,6,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87234 : Forces 13 101 10 [1,0,8,4,0,0,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step149029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149030⟩, True.intro⟩, True.intro⟩, step149031⟩, step149032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87235 : Forces 13 101 10 [1,0,8,4,0,0,6,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42183 : Forces 13 101 9 [1,0,8,4,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87231⟩, True.intro⟩, True.intro⟩, step87232⟩, step87233⟩, True.intro⟩, True.intro⟩, step87234⟩, step87235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87236 : Forces 13 101 10 [1,0,0,4,8,0,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step227205 : Forces 13 101 12 [1,9,0,4,8,0,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425166 : Forces 13 101 15 [1,9,11,4,8,0,6,7,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step425167 : Forces 13 101 15 [1,9,11,4,8,14,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425168 : Forces 13 101 15 [1,9,11,4,8,0,6,7,14,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step448471 : Forces 13 101 17 [1,9,11,4,8,0,6,7,0,14,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448472 : Forces 13 101 17 [1,9,11,4,8,16,6,7,0,14,3,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step448473 : Forces 13 101 17 [1,9,11,4,8,0,6,7,16,14,3,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step441812 : Forces 13 101 16 [1,9,11,4,8,0,6,7,0,14,3,2] [] Required := by
  refine splitGap ?_ step448471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448472⟩, True.intro⟩, True.intro⟩, step448473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425169 : Forces 13 101 15 [1,9,11,4,8,0,6,7,0,14,3,2] [] Required := by
  refine advance 2 4 ?_ step441812
  decide +kernel

theorem step388681 : Forces 13 101 14 [1,9,11,4,8,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step425166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425167⟩, True.intro⟩, True.intro⟩, step425168⟩, step425169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320425 : Forces 13 101 13 [1,9,11,4,8,0,6,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step388681
  decide +kernel

theorem step227206 : Forces 13 101 12 [1,9,11,4,8,0,6,7,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step320425
  decide +kernel

theorem step227207 : Forces 13 101 12 [1,9,0,4,8,11,6,7,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c3c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step227208 : Forces 13 101 12 [1,9,0,4,8,0,6,7,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step227209 : Forces 13 101 12 [1,9,0,4,8,0,6,7,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step149034 : Forces 13 101 11 [1,9,0,4,8,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step227205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227206⟩, True.intro⟩, True.intro⟩, step227207⟩, True.intro⟩, True.intro⟩, step227208⟩, step227209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87237 : Forces 13 101 10 [1,9,0,4,8,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149034
  decide +kernel

theorem step87238 : Forces 13 101 10 [1,0,9,4,8,0,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step87239 : Forces 13 101 10 [1,0,0,4,8,9,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step87240 : Forces 13 101 10 [1,0,0,4,8,0,6,7,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87241 : Forces 13 101 10 [1,0,0,4,8,0,6,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42184 : Forces 13 101 9 [1,0,0,4,8,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87237⟩, step87238⟩, True.intro⟩, True.intro⟩, step87239⟩, True.intro⟩, True.intro⟩, step87240⟩, step87241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87242 : Forces 13 101 10 [1,0,0,4,0,8,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step227210 : Forces 13 101 12 [1,9,0,4,0,8,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227211 : Forces 13 101 12 [1,9,11,4,0,8,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step320426 : Forces 13 101 13 [1,9,0,4,11,8,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320427 : Forces 13 101 13 [1,9,12,4,11,8,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step320428 : Forces 13 101 13 [1,9,0,4,11,8,6,7,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step320429 : Forces 13 101 13 [1,9,0,4,11,8,6,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227212 : Forces 13 101 12 [1,9,0,4,11,8,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step320426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320428⟩, step320429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320430 : Forces 13 101 13 [1,9,0,4,0,8,6,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320431 : Forces 13 101 13 [1,9,12,4,0,8,6,7,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step320432 : Forces 13 101 13 [1,9,0,4,12,8,6,7,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step320433 : Forces 13 101 13 [1,9,0,4,0,8,6,7,11,12,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227213 : Forces 13 101 12 [1,9,0,4,0,8,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step320430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320431⟩, True.intro⟩, step320432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227214 : Forces 13 101 12 [1,9,0,4,0,8,6,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step149035 : Forces 13 101 11 [1,9,0,4,0,8,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step227210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227211⟩, True.intro⟩, step227212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227213⟩, step227214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87243 : Forces 13 101 10 [1,9,0,4,0,8,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149035
  decide +kernel

theorem step87244 : Forces 13 101 10 [1,0,9,4,0,8,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step87245 : Forces 13 101 10 [1,0,0,4,9,8,6,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step149036 : Forces 13 101 11 [1,0,0,4,0,8,6,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320434 : Forces 13 101 13 [1,10,0,4,0,8,6,7,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320435 : Forces 13 101 13 [1,10,12,4,0,8,6,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320436 : Forces 13 101 13 [1,10,0,4,12,8,6,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320437 : Forces 13 101 13 [1,10,0,4,0,8,6,7,9,12,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step227215 : Forces 13 101 12 [1,10,0,4,0,8,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step320434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320435⟩, True.intro⟩, step320436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149037 : Forces 13 101 11 [1,10,0,4,0,8,6,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227215
  decide +kernel

theorem step149038 : Forces 13 101 11 [1,0,10,4,0,8,6,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step149039 : Forces 13 101 11 [1,0,0,4,10,8,6,7,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step149040 : Forces 13 101 11 [1,0,0,4,0,8,6,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87246 : Forces 13 101 10 [1,0,0,4,0,8,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step149036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149037⟩, step149038⟩, True.intro⟩, step149039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87247 : Forces 13 101 10 [1,0,0,4,0,8,6,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42185 : Forces 13 101 9 [1,0,0,4,0,8,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87243⟩, step87244⟩, True.intro⟩, step87245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87246⟩, step87247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87248 : Forces 13 101 10 [1,0,0,4,0,0,6,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step227216 : Forces 13 101 12 [1,9,0,4,0,0,6,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227217 : Forces 13 101 12 [1,9,11,4,0,0,6,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227218 : Forces 13 101 12 [1,9,0,4,11,0,6,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320438 : Forces 13 101 13 [1,9,0,4,0,11,6,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320439 : Forces 13 101 13 [1,9,12,4,0,11,6,7,8,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step320440 : Forces 13 101 13 [1,9,0,4,12,11,6,7,8,0,3,2] [] Required := by
  refine priced 4998 [(345,p 0xc98a48c520528e34518828c2),(172,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step320441 : Forces 13 101 13 [1,9,0,4,0,11,6,7,8,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227219 : Forces 13 101 12 [1,9,0,4,0,11,6,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step320438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320439⟩, True.intro⟩, step320440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227220 : Forces 13 101 12 [1,9,0,4,0,0,6,7,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149041 : Forces 13 101 11 [1,9,0,4,0,0,6,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step227216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227217⟩, True.intro⟩, step227218⟩, step227219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87249 : Forces 13 101 10 [1,9,0,4,0,0,6,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149041
  decide +kernel

theorem step87250 : Forces 13 101 10 [1,0,9,4,0,0,6,7,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step87251 : Forces 13 101 10 [1,0,0,4,9,0,6,7,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step87252 : Forces 13 101 10 [1,0,0,4,0,9,6,7,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87253 : Forces 13 101 10 [1,0,0,4,0,0,6,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x134472905962882),(1,p 0x113c62904922082),(1,p 0xf34529038e1882)] ?_
  decide +kernel

theorem step42186 : Forces 13 101 9 [1,0,0,4,0,0,6,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step87248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87249⟩, step87250⟩, True.intro⟩, step87251⟩, step87252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42187 : Forces 13 101 9 [1,0,0,4,0,0,6,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19103 : Forces 13 101 8 [1,0,0,4,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42182⟩, step42183⟩, True.intro⟩, step42184⟩, step42185⟩, True.intro⟩, True.intro⟩, step42186⟩, step42187⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
