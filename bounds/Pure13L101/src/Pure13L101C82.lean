import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22984 : Forces 13 101 9 [1,2,0,0,0,7,0,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22985 : Forces 13 101 9 [1,2,8,0,0,7,0,0,6,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x325a924d120e61a58841842082102),(1,p 0x325a924cf1ce61a58841842082102),(4,p 0x44739c294a)] ?_
  decide +kernel

theorem step102206 : Forces 13 101 11 [1,2,0,8,0,7,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102207 : Forces 13 101 11 [1,2,10,8,0,7,0,0,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step168269 : Forces 13 101 12 [1,2,0,8,10,7,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168270 : Forces 13 101 12 [1,2,11,8,10,7,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step168271 : Forces 13 101 12 [1,2,0,8,10,7,11,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step168272 : Forces 13 101 12 [1,2,0,8,10,7,0,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168273 : Forces 13 101 12 [1,2,0,8,10,7,0,0,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step102208 : Forces 13 101 11 [1,2,0,8,10,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168271⟩, step168272⟩, True.intro⟩, step168273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168274 : Forces 13 101 12 [1,2,0,8,0,7,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168275 : Forces 13 101 12 [1,2,11,8,0,7,10,0,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step255551 : Forces 13 101 13 [1,2,0,8,11,7,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255552 : Forces 13 101 13 [1,2,12,8,11,7,10,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step255553 : Forces 13 101 13 [1,2,0,8,11,7,10,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255554 : Forces 13 101 13 [1,2,0,8,11,7,10,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168276 : Forces 13 101 12 [1,2,0,8,11,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255553⟩, True.intro⟩, step255554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168277 : Forces 13 101 12 [1,2,0,8,0,7,10,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168278 : Forces 13 101 12 [1,2,0,8,0,7,10,0,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102209 : Forces 13 101 11 [1,2,0,8,0,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168275⟩, True.intro⟩, step168276⟩, True.intro⟩, True.intro⟩, step168277⟩, True.intro⟩, step168278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168279 : Forces 13 101 12 [1,2,0,8,0,7,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168280 : Forces 13 101 12 [1,2,11,8,0,7,0,10,6,0,4,5] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step255555 : Forces 13 101 13 [1,2,0,8,11,7,0,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255556 : Forces 13 101 13 [1,2,12,8,11,7,0,10,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step255557 : Forces 13 101 13 [1,2,0,8,11,7,12,10,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255558 : Forces 13 101 13 [1,2,0,8,11,7,0,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168281 : Forces 13 101 12 [1,2,0,8,11,7,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255557⟩, True.intro⟩, True.intro⟩, step255558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255559 : Forces 13 101 13 [1,2,0,8,0,7,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350076 : Forces 13 101 14 [1,2,12,8,0,7,11,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step350077 : Forces 13 101 14 [1,2,12,8,13,7,11,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step350078 : Forces 13 101 14 [1,2,12,8,0,7,11,10,6,13,4,5] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step255560 : Forces 13 101 13 [1,2,12,8,0,7,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step350076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255561 : Forces 13 101 13 [1,2,0,8,12,7,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255562 : Forces 13 101 13 [1,2,0,8,0,7,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168282 : Forces 13 101 12 [1,2,0,8,0,7,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255560⟩, True.intro⟩, step255561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168283 : Forces 13 101 12 [1,2,0,8,0,7,0,10,6,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102210 : Forces 13 101 11 [1,2,0,8,0,7,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168280⟩, True.intro⟩, step168281⟩, True.intro⟩, step168282⟩, True.intro⟩, True.intro⟩, step168283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102211 : Forces 13 101 11 [1,2,0,8,0,7,0,0,6,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e314824418820c2),(417,p 0x4d11ce61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step51366 : Forces 13 101 10 [1,2,0,8,0,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102207⟩, True.intro⟩, step102208⟩, True.intro⟩, step102209⟩, step102210⟩, True.intro⟩, step102211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22986 : Forces 13 101 9 [1,2,0,8,0,7,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51366
  decide +kernel

theorem step102212 : Forces 13 101 11 [1,2,0,0,8,7,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step102213 : Forces 13 101 11 [1,2,10,0,8,7,0,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step168284 : Forces 13 101 12 [1,2,0,10,8,7,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168285 : Forces 13 101 12 [1,2,11,10,8,7,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step168286 : Forces 13 101 12 [1,2,0,10,8,7,11,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255563 : Forces 13 101 13 [1,2,0,10,8,7,0,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255564 : Forces 13 101 13 [1,2,12,10,8,7,0,11,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step350079 : Forces 13 101 14 [1,2,0,10,8,7,12,11,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350080 : Forces 13 101 14 [1,2,13,10,8,7,12,11,6,0,4,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step350081 : Forces 13 101 14 [1,2,0,10,8,7,12,11,6,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step255565 : Forces 13 101 13 [1,2,0,10,8,7,12,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step350079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255566 : Forces 13 101 13 [1,2,0,10,8,7,0,11,6,12,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step168287 : Forces 13 101 12 [1,2,0,10,8,7,0,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step255563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255565⟩, True.intro⟩, True.intro⟩, step255566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168288 : Forces 13 101 12 [1,2,0,10,8,7,0,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102214 : Forces 13 101 11 [1,2,0,10,8,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168286⟩, step168287⟩, True.intro⟩, step168288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168289 : Forces 13 101 12 [1,2,0,0,8,7,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255567 : Forces 13 101 13 [1,2,11,0,8,7,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255568 : Forces 13 101 13 [1,2,11,12,8,7,10,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255569 : Forces 13 101 13 [1,2,11,0,8,7,10,12,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255570 : Forces 13 101 13 [1,2,11,0,8,7,10,0,6,12,4,5] [] Required := by
  refine priced 8 [(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step168290 : Forces 13 101 12 [1,2,11,0,8,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255569⟩, True.intro⟩, step255570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255571 : Forces 13 101 13 [1,2,0,11,8,7,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255572 : Forces 13 101 13 [1,2,12,11,8,7,10,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step350082 : Forces 13 101 14 [1,2,0,11,8,7,10,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350083 : Forces 13 101 14 [1,2,13,11,8,7,10,12,6,0,4,5] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step350084 : Forces 13 101 14 [1,2,0,11,8,7,10,12,6,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step255573 : Forces 13 101 13 [1,2,0,11,8,7,10,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step350082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350085 : Forces 13 101 14 [1,2,0,11,8,7,10,0,6,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350086 : Forces 13 101 14 [1,2,13,11,8,7,10,0,6,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350087 : Forces 13 101 14 [1,2,0,11,8,7,10,13,6,12,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step255574 : Forces 13 101 13 [1,2,0,11,8,7,10,0,6,12,4,5] [] Required := by
  refine splitGap ?_ step350085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168291 : Forces 13 101 12 [1,2,0,11,8,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255573⟩, True.intro⟩, step255574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168292 : Forces 13 101 12 [1,2,0,0,8,7,10,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168293 : Forces 13 101 12 [1,2,0,0,8,7,10,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102215 : Forces 13 101 11 [1,2,0,0,8,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168290⟩, step168291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168292⟩, True.intro⟩, step168293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168294 : Forces 13 101 12 [1,2,0,0,8,7,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168295 : Forces 13 101 12 [1,2,11,0,8,7,0,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step255575 : Forces 13 101 13 [1,2,0,11,8,7,0,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255576 : Forces 13 101 13 [1,2,12,11,8,7,0,10,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255577 : Forces 13 101 13 [1,2,0,11,8,7,12,10,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255578 : Forces 13 101 13 [1,2,0,11,8,7,0,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168296 : Forces 13 101 12 [1,2,0,11,8,7,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255577⟩, True.intro⟩, True.intro⟩, step255578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255579 : Forces 13 101 13 [1,2,0,0,8,7,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255580 : Forces 13 101 13 [1,2,12,0,8,7,11,10,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255581 : Forces 13 101 13 [1,2,0,12,8,7,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255582 : Forces 13 101 13 [1,2,0,0,8,7,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168297 : Forces 13 101 12 [1,2,0,0,8,7,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255580⟩, step255581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168298 : Forces 13 101 12 [1,2,0,0,8,7,0,10,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102216 : Forces 13 101 11 [1,2,0,0,8,7,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168295⟩, step168296⟩, True.intro⟩, True.intro⟩, step168297⟩, True.intro⟩, True.intro⟩, step168298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102217 : Forces 13 101 11 [1,2,0,0,8,7,0,0,6,10,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step51367 : Forces 13 101 10 [1,2,0,0,8,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102213⟩, step102214⟩, True.intro⟩, True.intro⟩, step102215⟩, step102216⟩, True.intro⟩, step102217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22987 : Forces 13 101 9 [1,2,0,0,8,7,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51367
  decide +kernel

theorem step102218 : Forces 13 101 11 [1,2,0,0,0,7,8,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step102219 : Forces 13 101 11 [1,2,10,0,0,7,8,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step168299 : Forces 13 101 12 [1,2,0,10,0,7,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168300 : Forces 13 101 12 [1,2,11,10,0,7,8,0,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step255583 : Forces 13 101 13 [1,2,0,10,11,7,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255584 : Forces 13 101 13 [1,2,12,10,11,7,8,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step255585 : Forces 13 101 13 [1,2,0,10,11,7,8,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255586 : Forces 13 101 13 [1,2,0,10,11,7,8,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168301 : Forces 13 101 12 [1,2,0,10,11,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255585⟩, True.intro⟩, step255586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255587 : Forces 13 101 13 [1,2,0,10,0,7,8,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255588 : Forces 13 101 13 [1,2,12,10,0,7,8,11,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step255589 : Forces 13 101 13 [1,2,0,10,12,7,8,11,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255590 : Forces 13 101 13 [1,2,0,10,0,7,8,11,6,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step168302 : Forces 13 101 12 [1,2,0,10,0,7,8,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step255587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255588⟩, True.intro⟩, step255589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168303 : Forces 13 101 12 [1,2,0,10,0,7,8,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102220 : Forces 13 101 11 [1,2,0,10,0,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168300⟩, True.intro⟩, step168301⟩, True.intro⟩, True.intro⟩, step168302⟩, True.intro⟩, step168303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168304 : Forces 13 101 12 [1,2,0,0,10,7,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255591 : Forces 13 101 13 [1,2,11,0,10,7,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255592 : Forces 13 101 13 [1,2,11,12,10,7,8,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255593 : Forces 13 101 13 [1,2,11,0,10,7,8,12,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255594 : Forces 13 101 13 [1,2,11,0,10,7,8,0,6,12,4,5] [] Required := by
  refine priced 8 [(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step168305 : Forces 13 101 12 [1,2,11,0,10,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255593⟩, True.intro⟩, step255594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255595 : Forces 13 101 13 [1,2,0,11,10,7,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255596 : Forces 13 101 13 [1,2,12,11,10,7,8,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step350088 : Forces 13 101 14 [1,2,0,11,10,7,8,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350089 : Forces 13 101 14 [1,2,13,11,10,7,8,12,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step350090 : Forces 13 101 14 [1,2,0,11,10,7,8,12,6,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step255597 : Forces 13 101 13 [1,2,0,11,10,7,8,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step350088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255598 : Forces 13 101 13 [1,2,0,11,10,7,8,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168306 : Forces 13 101 12 [1,2,0,11,10,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255597⟩, True.intro⟩, step255598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168307 : Forces 13 101 12 [1,2,0,0,10,7,8,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168308 : Forces 13 101 12 [1,2,0,0,10,7,8,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102221 : Forces 13 101 11 [1,2,0,0,10,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168305⟩, step168306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168307⟩, True.intro⟩, step168308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168309 : Forces 13 101 12 [1,2,0,0,0,7,8,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168310 : Forces 13 101 12 [1,2,11,0,0,7,8,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step255599 : Forces 13 101 13 [1,2,0,11,0,7,8,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255600 : Forces 13 101 13 [1,2,12,11,0,7,8,10,6,0,4,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step350091 : Forces 13 101 14 [1,2,0,11,12,7,8,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350092 : Forces 13 101 14 [1,2,13,11,12,7,8,10,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350093 : Forces 13 101 14 [1,2,0,11,12,7,8,10,6,13,4,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step255601 : Forces 13 101 13 [1,2,0,11,12,7,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step350091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255602 : Forces 13 101 13 [1,2,0,11,0,7,8,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168311 : Forces 13 101 12 [1,2,0,11,0,7,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255600⟩, True.intro⟩, step255601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168312 : Forces 13 101 12 [1,2,0,0,11,7,8,10,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168313 : Forces 13 101 12 [1,2,0,0,0,7,8,10,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102222 : Forces 13 101 11 [1,2,0,0,0,7,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168310⟩, step168311⟩, step168312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102223 : Forces 13 101 11 [1,2,0,0,0,7,8,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step51368 : Forces 13 101 10 [1,2,0,0,0,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102219⟩, step102220⟩, step102221⟩, True.intro⟩, True.intro⟩, step102222⟩, True.intro⟩, step102223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22988 : Forces 13 101 9 [1,2,0,0,0,7,8,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51368
  decide +kernel

theorem step102224 : Forces 13 101 11 [1,2,0,0,0,7,0,8,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102225 : Forces 13 101 11 [1,2,10,0,0,7,0,8,6,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x5a941ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step168314 : Forces 13 101 12 [1,2,0,10,0,7,0,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168315 : Forces 13 101 12 [1,2,11,10,0,7,0,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255603 : Forces 13 101 13 [1,2,0,10,11,7,0,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255604 : Forces 13 101 13 [1,2,12,10,11,7,0,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350094 : Forces 13 101 14 [1,2,0,10,11,7,12,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350095 : Forces 13 101 14 [1,2,13,10,11,7,12,8,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step350096 : Forces 13 101 14 [1,2,0,10,11,7,12,8,6,13,4,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step255605 : Forces 13 101 13 [1,2,0,10,11,7,12,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255606 : Forces 13 101 13 [1,2,0,10,11,7,0,8,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168316 : Forces 13 101 12 [1,2,0,10,11,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255605⟩, True.intro⟩, True.intro⟩, step255606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255607 : Forces 13 101 13 [1,2,0,10,0,7,11,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255608 : Forces 13 101 13 [1,2,12,10,0,7,11,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255609 : Forces 13 101 13 [1,2,0,10,12,7,11,8,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255610 : Forces 13 101 13 [1,2,0,10,0,7,11,8,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168317 : Forces 13 101 12 [1,2,0,10,0,7,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255608⟩, True.intro⟩, step255609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168318 : Forces 13 101 12 [1,2,0,10,0,7,0,8,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102226 : Forces 13 101 11 [1,2,0,10,0,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168315⟩, True.intro⟩, step168316⟩, True.intro⟩, step168317⟩, True.intro⟩, True.intro⟩, step168318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168319 : Forces 13 101 12 [1,2,0,0,10,7,0,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168320 : Forces 13 101 12 [1,2,11,0,10,7,0,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255611 : Forces 13 101 13 [1,2,0,11,10,7,0,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255612 : Forces 13 101 13 [1,2,12,11,10,7,0,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350097 : Forces 13 101 14 [1,2,0,11,10,7,12,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350098 : Forces 13 101 14 [1,2,13,11,10,7,12,8,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step350099 : Forces 13 101 14 [1,2,0,11,10,7,12,8,6,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step255613 : Forces 13 101 13 [1,2,0,11,10,7,12,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255614 : Forces 13 101 13 [1,2,0,11,10,7,0,8,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168321 : Forces 13 101 12 [1,2,0,11,10,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255613⟩, True.intro⟩, True.intro⟩, step255614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255615 : Forces 13 101 13 [1,2,0,0,10,7,11,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255616 : Forces 13 101 13 [1,2,12,0,10,7,11,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350100 : Forces 13 101 14 [1,2,0,12,10,7,11,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350101 : Forces 13 101 14 [1,2,13,12,10,7,11,8,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step350102 : Forces 13 101 14 [1,2,0,12,10,7,11,8,6,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255617 : Forces 13 101 13 [1,2,0,12,10,7,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255618 : Forces 13 101 13 [1,2,0,0,10,7,11,8,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168322 : Forces 13 101 12 [1,2,0,0,10,7,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255616⟩, step255617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168323 : Forces 13 101 12 [1,2,0,0,10,7,0,8,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step102227 : Forces 13 101 11 [1,2,0,0,10,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168320⟩, step168321⟩, True.intro⟩, True.intro⟩, step168322⟩, True.intro⟩, True.intro⟩, step168323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168324 : Forces 13 101 12 [1,2,0,0,0,7,10,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168325 : Forces 13 101 12 [1,2,11,0,0,7,10,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255619 : Forces 13 101 13 [1,2,0,11,0,7,10,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255620 : Forces 13 101 13 [1,2,12,11,0,7,10,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350103 : Forces 13 101 14 [1,2,0,11,12,7,10,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350104 : Forces 13 101 14 [1,2,13,11,12,7,10,8,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step350105 : Forces 13 101 14 [1,2,0,11,12,7,10,8,6,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step255621 : Forces 13 101 13 [1,2,0,11,12,7,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255622 : Forces 13 101 13 [1,2,0,11,0,7,10,8,6,12,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168326 : Forces 13 101 12 [1,2,0,11,0,7,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255620⟩, True.intro⟩, step255621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168327 : Forces 13 101 12 [1,2,0,0,11,7,10,8,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168328 : Forces 13 101 12 [1,2,0,0,0,7,10,8,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102228 : Forces 13 101 11 [1,2,0,0,0,7,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168325⟩, step168326⟩, step168327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102229 : Forces 13 101 11 [1,2,0,0,0,7,0,8,6,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51369 : Forces 13 101 10 [1,2,0,0,0,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step102224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102225⟩, step102226⟩, step102227⟩, True.intro⟩, step102228⟩, True.intro⟩, True.intro⟩, step102229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22989 : Forces 13 101 9 [1,2,0,0,0,7,0,8,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51369
  decide +kernel

theorem step22990 : Forces 13 101 9 [1,2,0,0,0,7,0,0,6,8,4,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10665 : Forces 13 101 8 [1,2,0,0,0,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step22984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22985⟩, step22986⟩, step22987⟩, True.intro⟩, step22988⟩, step22989⟩, True.intro⟩, step22990⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
