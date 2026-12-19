import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58676 : Forces 13 101 10 [1,5,0,0,0,8,2,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step58677 : Forces 13 101 10 [1,5,9,0,0,8,2,0,0,0,3,4] [] Required := by
  refine priced 10002 [(1429,p 0x32ba64a0e21061e58841842082102),(1428,p 0x154d121071a2108),(1429,p 0x152529162108)] ?_
  decide +kernel

theorem step178338 : Forces 13 101 12 [1,5,0,9,0,8,2,0,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step178339 : Forces 13 101 12 [1,5,11,9,0,8,2,0,0,0,3,4] [] Required := by
  refine priced 10000 [(333,p 0x6594c941c420c3c72902946),(667,p 0x32ca64a0e21061e3148),(333,p 0x32aa64a0e21061e3148),(667,p 0x32aa64a0e21061e2948)] ?_
  decide +kernel

theorem step266263 : Forces 13 101 13 [1,5,0,9,11,8,2,0,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step266264 : Forces 13 101 13 [1,5,12,9,11,8,2,0,0,0,3,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step356013 : Forces 13 101 14 [1,5,0,9,11,8,2,12,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356014 : Forces 13 101 14 [1,5,13,9,11,8,2,12,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step356015 : Forces 13 101 14 [1,5,0,9,11,8,2,12,13,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step356016 : Forces 13 101 14 [1,5,0,9,11,8,2,12,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266265 : Forces 13 101 13 [1,5,0,9,11,8,2,12,0,0,3,4] [] Required := by
  refine splitGap ?_ step356013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356015⟩, step356016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356017 : Forces 13 101 14 [1,5,0,9,11,8,2,0,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356018 : Forces 13 101 14 [1,5,13,9,11,8,2,0,12,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step356019 : Forces 13 101 14 [1,5,0,9,11,8,2,13,12,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step356020 : Forces 13 101 14 [1,5,0,9,11,8,2,0,12,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266266 : Forces 13 101 13 [1,5,0,9,11,8,2,0,12,0,3,4] [] Required := by
  refine splitGap ?_ step356017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356019⟩, True.intro⟩, step356020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266267 : Forces 13 101 13 [1,5,0,9,11,8,2,0,0,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178340 : Forces 13 101 12 [1,5,0,9,11,8,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step266263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266265⟩, step266266⟩, step266267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266268 : Forces 13 101 13 [1,5,0,9,0,8,2,11,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step266269 : Forces 13 101 13 [1,5,12,9,0,8,2,11,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step266270 : Forces 13 101 13 [1,5,0,9,12,8,2,11,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407399 : Forces 13 101 15 [1,5,0,9,0,8,2,11,12,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407400 : Forces 13 101 15 [1,5,14,9,0,8,2,11,12,0,3,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step407401 : Forces 13 101 15 [1,5,0,9,14,8,2,11,12,0,3,4] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step407402 : Forces 13 101 15 [1,5,0,9,0,8,2,11,12,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step356021 : Forces 13 101 14 [1,5,0,9,0,8,2,11,12,0,3,4] [] Required := by
  refine splitGap ?_ step407399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407400⟩, True.intro⟩, step407401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266271 : Forces 13 101 13 [1,5,0,9,0,8,2,11,12,0,3,4] [] Required := by
  refine advance 6 8 ?_ step356021
  decide +kernel

theorem step266272 : Forces 13 101 13 [1,5,0,9,0,8,2,11,0,12,3,4] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step178341 : Forces 13 101 12 [1,5,0,9,0,8,2,11,0,0,3,4] [] Required := by
  refine splitGap ?_ step266268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266269⟩, True.intro⟩, step266270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266271⟩, step266272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266273 : Forces 13 101 13 [1,5,0,9,0,8,2,0,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step266274 : Forces 13 101 13 [1,5,12,9,0,8,2,0,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x192d49264a0e21061e3948),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356022 : Forces 13 101 14 [1,5,0,9,12,8,2,0,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356023 : Forces 13 101 14 [1,5,13,9,12,8,2,0,11,0,3,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step356024 : Forces 13 101 14 [1,5,0,9,12,8,2,13,11,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step356025 : Forces 13 101 14 [1,5,0,9,12,8,2,0,11,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step266275 : Forces 13 101 13 [1,5,0,9,12,8,2,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step356022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356024⟩, True.intro⟩, step356025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356026 : Forces 13 101 14 [1,5,0,9,0,8,2,12,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356027 : Forces 13 101 14 [1,5,13,9,0,8,2,12,11,0,3,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step356028 : Forces 13 101 14 [1,5,0,9,13,8,2,12,11,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step433608 : Forces 13 101 16 [1,5,0,9,0,8,2,12,11,13,3,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433609 : Forces 13 101 16 [1,5,15,9,0,8,2,12,11,13,3,4] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433610 : Forces 13 101 16 [1,5,0,9,15,8,2,12,11,13,3,4] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step407403 : Forces 13 101 15 [1,5,0,9,0,8,2,12,11,13,3,4] [] Required := by
  refine splitGap ?_ step433608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433609⟩, True.intro⟩, step433610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356029 : Forces 13 101 14 [1,5,0,9,0,8,2,12,11,13,3,4] [] Required := by
  refine advance 6 8 ?_ step407403
  decide +kernel

theorem step266276 : Forces 13 101 13 [1,5,0,9,0,8,2,12,11,0,3,4] [] Required := by
  refine splitGap ?_ step356026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356027⟩, True.intro⟩, step356028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356030 : Forces 13 101 14 [1,5,0,9,0,8,2,0,11,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356031 : Forces 13 101 14 [1,5,13,9,0,8,2,0,11,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step356032 : Forces 13 101 14 [1,5,0,9,13,8,2,0,11,12,3,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step356033 : Forces 13 101 14 [1,5,0,9,0,8,2,13,11,12,3,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step266277 : Forces 13 101 13 [1,5,0,9,0,8,2,0,11,12,3,4] [] Required := by
  refine splitGap ?_ step356030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356031⟩, True.intro⟩, step356032⟩, True.intro⟩, True.intro⟩, step356033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178342 : Forces 13 101 12 [1,5,0,9,0,8,2,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step266273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266274⟩, True.intro⟩, step266275⟩, True.intro⟩, True.intro⟩, step266276⟩, True.intro⟩, step266277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266278 : Forces 13 101 13 [1,5,0,9,0,8,2,0,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step266279 : Forces 13 101 13 [1,5,12,9,0,8,2,0,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step356034 : Forces 13 101 14 [1,5,0,9,12,8,2,0,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356035 : Forces 13 101 14 [1,5,13,9,12,8,2,0,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356036 : Forces 13 101 14 [1,5,0,9,12,8,2,13,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356037 : Forces 13 101 14 [1,5,0,9,12,8,2,0,13,11,3,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step266280 : Forces 13 101 13 [1,5,0,9,12,8,2,0,0,11,3,4] [] Required := by
  refine splitGap ?_ step356034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356036⟩, step356037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266281 : Forces 13 101 13 [1,5,0,9,0,8,2,12,0,11,3,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step356038 : Forces 13 101 14 [1,5,0,9,0,8,2,0,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356039 : Forces 13 101 14 [1,5,13,9,0,8,2,0,12,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356040 : Forces 13 101 14 [1,5,0,9,13,8,2,0,12,11,3,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step356041 : Forces 13 101 14 [1,5,0,9,0,8,2,13,12,11,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266282 : Forces 13 101 13 [1,5,0,9,0,8,2,0,12,11,3,4] [] Required := by
  refine splitGap ?_ step356038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356039⟩, True.intro⟩, step356040⟩, True.intro⟩, True.intro⟩, step356041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178343 : Forces 13 101 12 [1,5,0,9,0,8,2,0,0,11,3,4] [] Required := by
  refine splitGap ?_ step266278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266279⟩, True.intro⟩, step266280⟩, True.intro⟩, True.intro⟩, step266281⟩, step266282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111086 : Forces 13 101 11 [1,5,0,9,0,8,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step178338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178339⟩, True.intro⟩, step178340⟩, True.intro⟩, True.intro⟩, step178341⟩, step178342⟩, step178343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58678 : Forces 13 101 10 [1,5,0,9,0,8,2,0,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step111086
  decide +kernel

theorem step178344 : Forces 13 101 12 [1,5,0,0,9,8,2,0,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step178345 : Forces 13 101 12 [1,5,11,0,9,8,2,0,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step266283 : Forces 13 101 13 [1,5,0,11,9,8,2,0,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step266284 : Forces 13 101 13 [1,5,12,11,9,8,2,0,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step266285 : Forces 13 101 13 [1,5,0,11,9,8,2,12,0,0,3,4] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356042 : Forces 13 101 14 [1,5,0,11,9,8,2,0,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356043 : Forces 13 101 14 [1,5,13,11,9,8,2,0,12,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step356044 : Forces 13 101 14 [1,5,0,11,9,8,2,13,12,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step356045 : Forces 13 101 14 [1,5,0,11,9,8,2,0,12,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266286 : Forces 13 101 13 [1,5,0,11,9,8,2,0,12,0,3,4] [] Required := by
  refine splitGap ?_ step356042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356044⟩, True.intro⟩, step356045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266287 : Forces 13 101 13 [1,5,0,11,9,8,2,0,0,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178346 : Forces 13 101 12 [1,5,0,11,9,8,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step266283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266285⟩, step266286⟩, step266287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178347 : Forces 13 101 12 [1,5,0,0,9,8,2,11,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step266288 : Forces 13 101 13 [1,5,0,0,9,8,2,0,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step266289 : Forces 13 101 13 [1,5,12,0,9,8,2,0,11,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step356046 : Forces 13 101 14 [1,5,0,12,9,8,2,0,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356047 : Forces 13 101 14 [1,5,13,12,9,8,2,0,11,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step356048 : Forces 13 101 14 [1,5,0,12,9,8,2,13,11,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step356049 : Forces 13 101 14 [1,5,0,12,9,8,2,0,11,13,3,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step266290 : Forces 13 101 13 [1,5,0,12,9,8,2,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step356046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356048⟩, True.intro⟩, step356049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266291 : Forces 13 101 13 [1,5,0,0,9,8,2,12,11,0,3,4] [] Required := by
  refine priced 10006 [(417,p 0x64c5246290314718a3133c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step266292 : Forces 13 101 13 [1,5,0,0,9,8,2,0,11,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178348 : Forces 13 101 12 [1,5,0,0,9,8,2,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step266288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266289⟩, step266290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266291⟩, True.intro⟩, step266292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178349 : Forces 13 101 12 [1,5,0,0,9,8,2,0,0,11,3,4] [] Required := by
  refine priced 10 [(1,p 0xca64a0e210610828f24318818c2),(2,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step111087 : Forces 13 101 11 [1,5,0,0,9,8,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step178344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178345⟩, step178346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178347⟩, step178348⟩, step178349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58679 : Forces 13 101 10 [1,5,0,0,9,8,2,0,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step111087
  decide +kernel

theorem step58680 : Forces 13 101 10 [1,5,0,0,0,8,2,9,0,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step178350 : Forces 13 101 12 [1,5,0,0,0,8,2,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step266293 : Forces 13 101 13 [1,5,11,0,0,8,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step356050 : Forces 13 101 14 [1,5,11,12,0,8,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356051 : Forces 13 101 14 [1,5,11,12,13,8,2,0,9,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356052 : Forces 13 101 14 [1,5,11,12,0,8,2,13,9,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356053 : Forces 13 101 14 [1,5,11,12,0,8,2,0,9,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266294 : Forces 13 101 13 [1,5,11,12,0,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356051⟩, True.intro⟩, True.intro⟩, step356052⟩, True.intro⟩, step356053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356054 : Forces 13 101 14 [1,5,11,0,12,8,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407404 : Forces 13 101 15 [1,5,11,13,12,8,2,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407405 : Forces 13 101 15 [1,5,11,13,12,8,2,14,9,0,3,4] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step407406 : Forces 13 101 15 [1,5,11,13,12,8,2,0,9,14,3,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step356055 : Forces 13 101 14 [1,5,11,13,12,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step407404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407405⟩, True.intro⟩, step407406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356056 : Forces 13 101 14 [1,5,11,0,12,8,2,13,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step356057 : Forces 13 101 14 [1,5,11,0,12,8,2,0,9,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step266295 : Forces 13 101 13 [1,5,11,0,12,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356056⟩, True.intro⟩, step356057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266296 : Forces 13 101 13 [1,5,11,0,0,8,2,12,9,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step266297 : Forces 13 101 13 [1,5,11,0,0,8,2,0,9,12,3,4] [] Required := by
  refine priced 10000 [(1579,p 0x264a0e21061e68841842082102),(526,p 0x26420e21061e2108)] ?_
  decide +kernel

theorem step178351 : Forces 13 101 12 [1,5,11,0,0,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266294⟩, step266295⟩, True.intro⟩, True.intro⟩, step266296⟩, True.intro⟩, step266297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266298 : Forces 13 101 13 [1,5,0,11,0,8,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step356058 : Forces 13 101 14 [1,5,12,11,0,8,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356059 : Forces 13 101 14 [1,5,12,11,13,8,2,0,9,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356060 : Forces 13 101 14 [1,5,12,11,0,8,2,13,9,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356061 : Forces 13 101 14 [1,5,12,11,0,8,2,0,9,13,3,4] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step266299 : Forces 13 101 13 [1,5,12,11,0,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356059⟩, True.intro⟩, True.intro⟩, step356060⟩, True.intro⟩, step356061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356062 : Forces 13 101 14 [1,5,0,11,12,8,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407407 : Forces 13 101 15 [1,5,13,11,12,8,2,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407408 : Forces 13 101 15 [1,5,13,11,12,8,2,14,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step407409 : Forces 13 101 15 [1,5,13,11,12,8,2,0,9,14,3,4] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step356063 : Forces 13 101 14 [1,5,13,11,12,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step407407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407408⟩, True.intro⟩, step407409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356064 : Forces 13 101 14 [1,5,0,11,12,8,2,13,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step356065 : Forces 13 101 14 [1,5,0,11,12,8,2,0,9,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step266300 : Forces 13 101 13 [1,5,0,11,12,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356064⟩, True.intro⟩, step356065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356066 : Forces 13 101 14 [1,5,0,11,0,8,2,12,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356067 : Forces 13 101 14 [1,5,13,11,0,8,2,12,9,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e3148),(1666,p 0x294a)] ?_
  decide +kernel

theorem step356068 : Forces 13 101 14 [1,5,0,11,13,8,2,12,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356069 : Forces 13 101 14 [1,5,0,11,0,8,2,12,9,13,3,4] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step266301 : Forces 13 101 13 [1,5,0,11,0,8,2,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step356066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356067⟩, True.intro⟩, step356068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266302 : Forces 13 101 13 [1,5,0,11,0,8,2,0,9,12,3,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e294824318818c2)] ?_
  decide +kernel

theorem step178352 : Forces 13 101 12 [1,5,0,11,0,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266299⟩, True.intro⟩, step266300⟩, True.intro⟩, True.intro⟩, step266301⟩, True.intro⟩, step266302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266303 : Forces 13 101 13 [1,5,0,0,11,8,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356070 : Forces 13 101 14 [1,5,12,0,11,8,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407410 : Forces 13 101 15 [1,5,12,13,11,8,2,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407411 : Forces 13 101 15 [1,5,12,13,11,8,2,14,9,0,3,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step407412 : Forces 13 101 15 [1,5,12,13,11,8,2,0,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356071 : Forces 13 101 14 [1,5,12,13,11,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step407410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407411⟩, True.intro⟩, step407412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407413 : Forces 13 101 15 [1,5,12,0,11,8,2,13,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407414 : Forces 13 101 15 [1,5,12,14,11,8,2,13,9,0,3,4] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step407415 : Forces 13 101 15 [1,5,12,0,11,8,2,13,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356072 : Forces 13 101 14 [1,5,12,0,11,8,2,13,9,0,3,4] [] Required := by
  refine splitGap ?_ step407413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407416 : Forces 13 101 15 [1,5,12,0,11,8,2,0,9,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step407417 : Forces 13 101 15 [1,5,12,14,11,8,2,0,9,13,3,4] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step407418 : Forces 13 101 15 [1,5,12,0,11,8,2,14,9,13,3,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step356073 : Forces 13 101 14 [1,5,12,0,11,8,2,0,9,13,3,4] [] Required := by
  refine splitGap ?_ step407416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266304 : Forces 13 101 13 [1,5,12,0,11,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356072⟩, True.intro⟩, step356073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356074 : Forces 13 101 14 [1,5,0,12,11,8,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356075 : Forces 13 101 14 [1,5,13,12,11,8,2,0,9,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step356076 : Forces 13 101 14 [1,5,0,12,11,8,2,13,9,0,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407419 : Forces 13 101 15 [1,5,0,12,11,8,2,0,9,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407420 : Forces 13 101 15 [1,5,14,12,11,8,2,0,9,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step407421 : Forces 13 101 15 [1,5,0,12,11,8,2,14,9,13,3,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step356077 : Forces 13 101 14 [1,5,0,12,11,8,2,0,9,13,3,4] [] Required := by
  refine splitGap ?_ step407419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266305 : Forces 13 101 13 [1,5,0,12,11,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356076⟩, True.intro⟩, step356077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266306 : Forces 13 101 13 [1,5,0,0,11,8,2,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step266307 : Forces 13 101 13 [1,5,0,0,11,8,2,0,9,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178353 : Forces 13 101 12 [1,5,0,0,11,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266304⟩, step266305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266306⟩, True.intro⟩, step266307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178354 : Forces 13 101 12 [1,5,0,0,0,8,2,11,9,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x325a923cb24318818c2),(1,p 0x59218c6)] ?_
  decide +kernel

theorem step178355 : Forces 13 101 12 [1,5,0,0,0,8,2,0,9,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step111088 : Forces 13 101 11 [1,5,0,0,0,8,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step178350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178351⟩, step178352⟩, step178353⟩, True.intro⟩, True.intro⟩, step178354⟩, True.intro⟩, step178355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58681 : Forces 13 101 10 [1,5,0,0,0,8,2,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step111088
  decide +kernel

theorem step58682 : Forces 13 101 10 [1,5,0,0,0,8,2,0,0,9,3,4] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step27082 : Forces 13 101 9 [1,5,0,0,0,8,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step58676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58677⟩, step58678⟩, step58679⟩, True.intro⟩, True.intro⟩, step58680⟩, step58681⟩, step58682⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
