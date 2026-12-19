import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42657 : Forces 13 101 9 [1,0,0,7,0,4,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step230210 : Forces 13 101 12 [1,8,0,7,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step324204 : Forces 13 101 13 [1,8,11,7,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step324205 : Forces 13 101 13 [1,8,11,7,12,4,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324206 : Forces 13 101 13 [1,8,11,7,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step391231 : Forces 13 101 14 [1,8,11,7,0,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391232 : Forces 13 101 14 [1,8,11,7,13,4,6,0,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step391233 : Forces 13 101 14 [1,8,11,7,0,4,6,13,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step391234 : Forces 13 101 14 [1,8,11,7,0,4,6,0,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step324207 : Forces 13 101 13 [1,8,11,7,0,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391232⟩, True.intro⟩, True.intro⟩, step391233⟩, True.intro⟩, step391234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391235 : Forces 13 101 14 [1,8,11,7,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step391236 : Forces 13 101 14 [1,8,11,7,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391237 : Forces 13 101 14 [1,8,11,7,0,4,6,13,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step426567 : Forces 13 101 15 [1,8,11,7,0,4,6,0,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step426568 : Forces 13 101 15 [1,8,11,7,14,4,6,0,13,12,3,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step426569 : Forces 13 101 15 [1,8,11,7,0,4,6,14,13,12,3,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step391238 : Forces 13 101 14 [1,8,11,7,0,4,6,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step426567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426568⟩, True.intro⟩, True.intro⟩, step426569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324208 : Forces 13 101 13 [1,8,11,7,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step391235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391236⟩, True.intro⟩, True.intro⟩, step391237⟩, step391238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230211 : Forces 13 101 12 [1,8,11,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324205⟩, True.intro⟩, True.intro⟩, step324206⟩, step324207⟩, step324208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324209 : Forces 13 101 13 [1,8,0,7,11,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step324210 : Forces 13 101 13 [1,8,12,7,11,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step324211 : Forces 13 101 13 [1,8,0,7,11,4,6,12,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step391239 : Forces 13 101 14 [1,8,0,7,11,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391240 : Forces 13 101 14 [1,8,13,7,11,4,6,0,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step426570 : Forces 13 101 15 [1,8,0,7,11,4,6,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426571 : Forces 13 101 15 [1,8,14,7,11,4,6,13,12,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step426572 : Forces 13 101 15 [1,8,0,7,11,4,6,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391241 : Forces 13 101 14 [1,8,0,7,11,4,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step426570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391242 : Forces 13 101 14 [1,8,0,7,11,4,6,0,12,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324212 : Forces 13 101 13 [1,8,0,7,11,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391241⟩, True.intro⟩, step391242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324213 : Forces 13 101 13 [1,8,0,7,11,4,6,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230212 : Forces 13 101 12 [1,8,0,7,11,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324211⟩, step324212⟩, step324213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324214 : Forces 13 101 13 [1,8,0,7,0,4,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step324215 : Forces 13 101 13 [1,8,12,7,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step391243 : Forces 13 101 14 [1,8,0,7,12,4,6,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391244 : Forces 13 101 14 [1,8,13,7,12,4,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step426573 : Forces 13 101 15 [1,8,0,7,12,4,6,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426574 : Forces 13 101 15 [1,8,14,7,12,4,6,11,13,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step426575 : Forces 13 101 15 [1,8,0,7,12,4,6,11,13,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391245 : Forces 13 101 14 [1,8,0,7,12,4,6,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step426573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391246 : Forces 13 101 14 [1,8,0,7,12,4,6,11,0,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324216 : Forces 13 101 13 [1,8,0,7,12,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step391243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391245⟩, step391246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391247 : Forces 13 101 14 [1,8,0,7,0,4,6,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391248 : Forces 13 101 14 [1,8,13,7,0,4,6,11,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step391249 : Forces 13 101 14 [1,8,0,7,13,4,6,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step426576 : Forces 13 101 15 [1,8,0,7,0,4,6,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426577 : Forces 13 101 15 [1,8,14,7,0,4,6,11,12,13,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step426578 : Forces 13 101 15 [1,8,0,7,14,4,6,11,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step391250 : Forces 13 101 14 [1,8,0,7,0,4,6,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step426576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426577⟩, True.intro⟩, step426578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324217 : Forces 13 101 13 [1,8,0,7,0,4,6,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step391247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391248⟩, True.intro⟩, step391249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324218 : Forces 13 101 13 [1,8,0,7,0,4,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230213 : Forces 13 101 12 [1,8,0,7,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step324214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324215⟩, True.intro⟩, step324216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324217⟩, step324218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324219 : Forces 13 101 13 [1,8,0,7,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391251 : Forces 13 101 14 [1,8,12,7,0,4,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391252 : Forces 13 101 14 [1,8,12,7,13,4,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step391253 : Forces 13 101 14 [1,8,12,7,0,4,6,13,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step391254 : Forces 13 101 14 [1,8,12,7,0,4,6,0,11,13,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step324220 : Forces 13 101 13 [1,8,12,7,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391252⟩, True.intro⟩, True.intro⟩, step391253⟩, True.intro⟩, step391254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391255 : Forces 13 101 14 [1,8,0,7,12,4,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391256 : Forces 13 101 14 [1,8,13,7,12,4,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step391257 : Forces 13 101 14 [1,8,0,7,12,4,6,13,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step391258 : Forces 13 101 14 [1,8,0,7,12,4,6,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324221 : Forces 13 101 13 [1,8,0,7,12,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391257⟩, True.intro⟩, step391258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391259 : Forces 13 101 14 [1,8,0,7,0,4,6,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391260 : Forces 13 101 14 [1,8,13,7,0,4,6,12,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step391261 : Forces 13 101 14 [1,8,0,7,13,4,6,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step391262 : Forces 13 101 14 [1,8,0,7,0,4,6,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324222 : Forces 13 101 13 [1,8,0,7,0,4,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step391259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391260⟩, True.intro⟩, step391261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391263 : Forces 13 101 14 [1,8,0,7,0,4,6,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391264 : Forces 13 101 14 [1,8,13,7,0,4,6,0,11,12,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step391265 : Forces 13 101 14 [1,8,0,7,13,4,6,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391266 : Forces 13 101 14 [1,8,0,7,0,4,6,13,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step324223 : Forces 13 101 13 [1,8,0,7,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step391263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391264⟩, True.intro⟩, step391265⟩, True.intro⟩, True.intro⟩, step391266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230214 : Forces 13 101 12 [1,8,0,7,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step324219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324220⟩, True.intro⟩, step324221⟩, True.intro⟩, True.intro⟩, step324222⟩, True.intro⟩, step324223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324224 : Forces 13 101 13 [1,8,0,7,0,4,6,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step391267 : Forces 13 101 14 [1,8,12,7,0,4,6,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step391268 : Forces 13 101 14 [1,8,12,7,13,4,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step391269 : Forces 13 101 14 [1,8,12,7,0,4,6,13,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step391270 : Forces 13 101 14 [1,8,12,7,0,4,6,0,13,11,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step324225 : Forces 13 101 13 [1,8,12,7,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step391267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391268⟩, True.intro⟩, True.intro⟩, step391269⟩, step391270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324226 : Forces 13 101 13 [1,8,0,7,12,4,6,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step391271 : Forces 13 101 14 [1,8,0,7,0,4,6,12,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step391272 : Forces 13 101 14 [1,8,13,7,0,4,6,12,0,11,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step391273 : Forces 13 101 14 [1,8,0,7,13,4,6,12,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step442335 : Forces 13 101 16 [1,8,0,7,0,4,6,12,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442336 : Forces 13 101 16 [1,8,15,7,0,4,6,12,13,11,3,2] [] Required := by
  refine collision 0 3 8 10 24 ?_
  decide +kernel

theorem step442337 : Forces 13 101 16 [1,8,0,7,15,4,6,12,13,11,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step426579 : Forces 13 101 15 [1,8,0,7,0,4,6,12,13,11,3,2] [] Required := by
  refine splitGap ?_ step442335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442336⟩, True.intro⟩, step442337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391274 : Forces 13 101 14 [1,8,0,7,0,4,6,12,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426579
  decide +kernel

theorem step324227 : Forces 13 101 13 [1,8,0,7,0,4,6,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step391271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391272⟩, True.intro⟩, step391273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391275 : Forces 13 101 14 [1,8,0,7,0,4,6,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391276 : Forces 13 101 14 [1,8,13,7,0,4,6,0,12,11,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step391277 : Forces 13 101 14 [1,8,0,7,13,4,6,0,12,11,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step391278 : Forces 13 101 14 [1,8,0,7,0,4,6,13,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step324228 : Forces 13 101 13 [1,8,0,7,0,4,6,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step391275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391276⟩, True.intro⟩, step391277⟩, True.intro⟩, True.intro⟩, step391278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230215 : Forces 13 101 12 [1,8,0,7,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step324224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324225⟩, True.intro⟩, step324226⟩, True.intro⟩, True.intro⟩, step324227⟩, step324228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150744 : Forces 13 101 11 [1,8,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230211⟩, True.intro⟩, step230212⟩, True.intro⟩, True.intro⟩, step230213⟩, step230214⟩, step230215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88426 : Forces 13 101 10 [1,8,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150744
  decide +kernel

theorem step42658 : Forces 13 101 9 [1,8,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88426
  decide +kernel

theorem step88427 : Forces 13 101 10 [1,0,8,7,0,4,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88428 : Forces 13 101 10 [1,9,8,7,0,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88429 : Forces 13 101 10 [1,0,8,7,9,4,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88430 : Forces 13 101 10 [1,0,8,7,0,4,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88431 : Forces 13 101 10 [1,0,8,7,0,4,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step230216 : Forces 13 101 12 [1,0,8,7,0,4,6,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step230217 : Forces 13 101 12 [1,11,8,7,0,4,6,0,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step230218 : Forces 13 101 12 [1,0,8,7,11,4,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230219 : Forces 13 101 12 [1,0,8,7,0,4,6,11,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e29262241481ca3162882),(1,p 0x12948d14a40a1082),(11,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step230220 : Forces 13 101 12 [1,0,8,7,0,4,6,0,11,9,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32520e25062239481ca3122082),(92,p 0x264a0e21061e394818a3122082),(1297,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step150745 : Forces 13 101 11 [1,0,8,7,0,4,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step230216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230217⟩, True.intro⟩, True.intro⟩, step230218⟩, True.intro⟩, True.intro⟩, step230219⟩, step230220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88432 : Forces 13 101 10 [1,0,8,7,0,4,6,0,0,9,3,2] [] Required := by
  refine advance 5 7 ?_ step150745
  decide +kernel

theorem step42659 : Forces 13 101 9 [1,0,8,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88428⟩, True.intro⟩, True.intro⟩, step88429⟩, True.intro⟩, True.intro⟩, step88430⟩, step88431⟩, step88432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42660 : Forces 13 101 9 [1,0,0,7,8,4,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step88433 : Forces 13 101 10 [1,0,0,7,0,4,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step88434 : Forces 13 101 10 [1,9,0,7,0,4,6,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step230221 : Forces 13 101 12 [1,0,9,7,0,4,6,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step391279 : Forces 13 101 14 [1,11,9,7,0,4,6,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step391280 : Forces 13 101 14 [1,11,9,7,13,4,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step391281 : Forces 13 101 14 [1,11,9,7,0,4,6,8,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step391282 : Forces 13 101 14 [1,11,9,7,0,4,6,8,0,13,3,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step324229 : Forces 13 101 13 [1,11,9,7,0,4,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391281⟩, step391282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230222 : Forces 13 101 12 [1,11,9,7,0,4,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step324229
  decide +kernel

theorem step230223 : Forces 13 101 12 [1,0,9,7,11,4,6,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step230224 : Forces 13 101 12 [1,0,9,7,0,4,6,8,11,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0xc98a48c520628e314626414820a31a3082),(741,p 0xc98a48f18a4122082)] ?_
  decide +kernel

theorem step230225 : Forces 13 101 12 [1,0,9,7,0,4,6,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150746 : Forces 13 101 11 [1,0,9,7,0,4,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step230221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230222⟩, True.intro⟩, True.intro⟩, step230223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230224⟩, step230225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88435 : Forces 13 101 10 [1,0,9,7,0,4,6,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150746
  decide +kernel

theorem step88436 : Forces 13 101 10 [1,0,0,7,9,4,6,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step88437 : Forces 13 101 10 [1,0,0,7,0,4,6,8,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88438 : Forces 13 101 10 [1,0,0,7,0,4,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42661 : Forces 13 101 9 [1,0,0,7,0,4,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88434⟩, step88435⟩, True.intro⟩, step88436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88437⟩, step88438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42662 : Forces 13 101 9 [1,0,0,7,0,4,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step88439 : Forces 13 101 10 [1,0,0,7,0,4,6,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step88440 : Forces 13 101 10 [1,9,0,7,0,4,6,0,0,8,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step324230 : Forces 13 101 13 [1,0,9,7,0,4,6,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step324231 : Forces 13 101 13 [1,12,9,7,0,4,6,0,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step324232 : Forces 13 101 13 [1,0,9,7,12,4,6,0,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step324233 : Forces 13 101 13 [1,0,9,7,0,4,6,12,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e25262239481ca3122082),(1,p 0x4a5218a50a1082),(4,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step324234 : Forces 13 101 13 [1,0,9,7,0,4,6,0,12,8,3,2] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394818a3122082),(1111,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step230226 : Forces 13 101 12 [1,0,9,7,0,4,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step324230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324231⟩, True.intro⟩, True.intro⟩, step324232⟩, True.intro⟩, True.intro⟩, step324233⟩, step324234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150747 : Forces 13 101 11 [1,0,9,7,0,4,6,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step230226
  decide +kernel

theorem step88441 : Forces 13 101 10 [1,0,9,7,0,4,6,0,0,8,3,2] [] Required := by
  refine advance 5 7 ?_ step150747
  decide +kernel

theorem step88442 : Forces 13 101 10 [1,0,0,7,9,4,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88443 : Forces 13 101 10 [1,0,0,7,0,4,6,9,0,8,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step88444 : Forces 13 101 10 [1,0,0,7,0,4,6,0,9,8,3,2] [] Required := by
  refine priced 10001 [(233,p 0x64a41c4a0c4472905922082),(930,p 0x4c941c420c3c62904922082),(697,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step42663 : Forces 13 101 9 [1,0,0,7,0,4,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step88439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88440⟩, step88441⟩, True.intro⟩, step88442⟩, True.intro⟩, True.intro⟩, step88443⟩, step88444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19215 : Forces 13 101 8 [1,0,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42658⟩, step42659⟩, True.intro⟩, step42660⟩, True.intro⟩, True.intro⟩, step42661⟩, step42662⟩, step42663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42664 : Forces 13 101 9 [1,0,0,0,7,4,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step42665 : Forces 13 101 9 [1,8,0,0,7,4,6,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x55321081218c6)] ?_
  decide +kernel

theorem step88445 : Forces 13 101 10 [1,0,8,0,7,4,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88446 : Forces 13 101 10 [1,9,8,0,7,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88447 : Forces 13 101 10 [1,0,8,9,7,4,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step88448 : Forces 13 101 10 [1,0,8,0,7,4,6,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step324235 : Forces 13 101 13 [1,0,8,0,7,4,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step426580 : Forces 13 101 15 [1,12,8,0,7,4,6,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426581 : Forces 13 101 15 [1,12,8,14,7,4,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step426582 : Forces 13 101 15 [1,12,8,0,7,4,6,14,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step426583 : Forces 13 101 15 [1,12,8,0,7,4,6,0,9,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step391283 : Forces 13 101 14 [1,12,8,0,7,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step426580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426582⟩, True.intro⟩, step426583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324236 : Forces 13 101 13 [1,12,8,0,7,4,6,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step391283
  decide +kernel

theorem step324237 : Forces 13 101 13 [1,0,8,12,7,4,6,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step324238 : Forces 13 101 13 [1,0,8,0,7,4,6,12,9,0,3,2] [] Required := by
  refine priced 42 [(2,p 0xc98a48c520628e314618a29320831e3882),(1,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step324239 : Forces 13 101 13 [1,0,8,0,7,4,6,0,9,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step230227 : Forces 13 101 12 [1,0,8,0,7,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324236⟩, True.intro⟩, step324237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324238⟩, True.intro⟩, step324239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150748 : Forces 13 101 11 [1,0,8,0,7,4,6,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230227
  decide +kernel

theorem step88449 : Forces 13 101 10 [1,0,8,0,7,4,6,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150748
  decide +kernel

theorem step88450 : Forces 13 101 10 [1,0,8,0,7,4,6,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42666 : Forces 13 101 9 [1,0,8,0,7,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88446⟩, True.intro⟩, step88447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88448⟩, step88449⟩, step88450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42667 : Forces 13 101 9 [1,0,0,8,7,4,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42668 : Forces 13 101 9 [1,0,0,0,7,4,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42669 : Forces 13 101 9 [1,0,0,0,7,4,6,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c21051e58e1882),(834,p 0x193149264a0e21061e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step42670 : Forces 13 101 9 [1,0,0,0,7,4,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19216 : Forces 13 101 8 [1,0,0,0,7,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42665⟩, step42666⟩, step42667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42668⟩, step42669⟩, step42670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42671 : Forces 13 101 9 [1,0,0,0,0,4,6,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step230228 : Forces 13 101 12 [1,8,0,0,0,4,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step230229 : Forces 13 101 12 [1,8,11,0,0,4,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(3334,p 0x2529162108)] ?_
  decide +kernel

theorem step324240 : Forces 13 101 13 [1,8,0,11,0,4,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step426584 : Forces 13 101 15 [1,8,12,11,0,4,6,7,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step426585 : Forces 13 101 15 [1,8,12,11,14,4,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step426586 : Forces 13 101 15 [1,8,12,11,0,4,6,7,14,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step426587 : Forces 13 101 15 [1,8,12,11,0,4,6,7,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391284 : Forces 13 101 14 [1,8,12,11,0,4,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step426584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426586⟩, step426587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324241 : Forces 13 101 13 [1,8,12,11,0,4,6,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391284
  decide +kernel

theorem step324242 : Forces 13 101 13 [1,8,0,11,12,4,6,7,0,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844718838c2),(1041,p 0xca64a501c318818c2),(209,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step426588 : Forces 13 101 15 [1,8,0,11,0,4,6,7,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step426589 : Forces 13 101 15 [1,8,14,11,0,4,6,7,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step426590 : Forces 13 101 15 [1,8,0,11,14,4,6,7,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step426591 : Forces 13 101 15 [1,8,0,11,0,4,6,7,12,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391285 : Forces 13 101 14 [1,8,0,11,0,4,6,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step426588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426589⟩, True.intro⟩, step426590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324243 : Forces 13 101 13 [1,8,0,11,0,4,6,7,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391285
  decide +kernel

theorem step324244 : Forces 13 101 13 [1,8,0,11,0,4,6,7,0,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step230230 : Forces 13 101 12 [1,8,0,11,0,4,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step324240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324241⟩, True.intro⟩, step324242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324243⟩, step324244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230231 : Forces 13 101 12 [1,8,0,0,11,4,6,7,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step324245 : Forces 13 101 13 [1,8,0,0,0,4,6,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324246 : Forces 13 101 13 [1,8,12,0,0,4,6,7,11,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x314a1a2108),(3334,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step426592 : Forces 13 101 15 [1,8,0,12,0,4,6,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442338 : Forces 13 101 16 [1,8,14,12,0,4,6,7,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448656 : Forces 13 101 17 [1,8,14,12,15,4,6,7,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step448657 : Forces 13 101 17 [1,8,14,12,15,4,6,7,11,16,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step442339 : Forces 13 101 16 [1,8,14,12,15,4,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step448656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442340 : Forces 13 101 16 [1,8,14,12,0,4,6,7,11,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step426593 : Forces 13 101 15 [1,8,14,12,0,4,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step442338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426594 : Forces 13 101 15 [1,8,0,12,14,4,6,7,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step426595 : Forces 13 101 15 [1,8,0,12,0,4,6,7,11,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391286 : Forces 13 101 14 [1,8,0,12,0,4,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step426592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426593⟩, True.intro⟩, step426594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324247 : Forces 13 101 13 [1,8,0,12,0,4,6,7,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391286
  decide +kernel

theorem step324248 : Forces 13 101 13 [1,8,0,0,12,4,6,7,11,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step324249 : Forces 13 101 13 [1,8,0,0,0,4,6,7,11,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step230232 : Forces 13 101 12 [1,8,0,0,0,4,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step324245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324246⟩, step324247⟩, step324248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230233 : Forces 13 101 12 [1,8,0,0,0,4,6,7,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a069218c6)] ?_
  decide +kernel

theorem step150749 : Forces 13 101 11 [1,8,0,0,0,4,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step230228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230229⟩, step230230⟩, step230231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230232⟩, step230233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88451 : Forces 13 101 10 [1,8,0,0,0,4,6,7,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150749
  decide +kernel

theorem step42672 : Forces 13 101 9 [1,8,0,0,0,4,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88451
  decide +kernel

theorem step42673 : Forces 13 101 9 [1,0,8,0,0,4,6,7,0,0,3,2] [] Required := by
  refine priced 10006 [(139,p 0x32c98940c49c624c4d320831e3882),(278,p 0x32c98940c49c624c4d120831a3082),(1250,p 0xca64a5034910830e1882),(277,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step88452 : Forces 13 101 10 [1,0,0,8,0,4,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step88453 : Forces 13 101 10 [1,9,0,8,0,4,6,7,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88454 : Forces 13 101 10 [1,0,9,8,0,4,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step88455 : Forces 13 101 10 [1,0,0,8,9,4,6,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step88456 : Forces 13 101 10 [1,0,0,8,0,4,6,7,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88457 : Forces 13 101 10 [1,0,0,8,0,4,6,7,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step42674 : Forces 13 101 9 [1,0,0,8,0,4,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88453⟩, step88454⟩, True.intro⟩, step88455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88456⟩, step88457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42675 : Forces 13 101 9 [1,0,0,0,8,4,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42676 : Forces 13 101 9 [1,0,0,0,0,4,6,7,8,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x326292314818a38b51899e6922082),(2857,p 0x59238a1082)] ?_
  decide +kernel

theorem step42677 : Forces 13 101 9 [1,0,0,0,0,4,6,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19217 : Forces 13 101 8 [1,0,0,0,0,4,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42672⟩, step42673⟩, step42674⟩, step42675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42676⟩, step42677⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
