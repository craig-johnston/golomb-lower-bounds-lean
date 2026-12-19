import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22008 : Forces 14 118 10 [1,7,0,0,0,0,6,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step41101 : Forces 14 118 11 [1,7,9,0,0,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step41102 : Forces 14 118 11 [1,7,9,10,0,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8caa520e44f18a40a51852882942),(715,p 0x1b356a2aa9483913c62902946)] ?_
  decide +kernel

theorem step79200 : Forces 14 118 12 [1,7,9,0,10,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79201 : Forces 14 118 12 [1,7,9,11,10,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step79202 : Forces 14 118 12 [1,7,9,0,10,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step79203 : Forces 14 118 12 [1,7,9,0,10,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step79204 : Forces 14 118 12 [1,7,9,0,10,0,6,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e54831478a41852082902),(370,p 0x366ad435692a520e44731468a41842082102)] ?_
  decide +kernel

theorem step79205 : Forces 14 118 12 [1,7,9,0,10,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41103 : Forces 14 118 11 [1,7,9,0,10,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79201⟩, True.intro⟩, step79202⟩, True.intro⟩, step79203⟩, step79204⟩, True.intro⟩, step79205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41104 : Forces 14 118 11 [1,7,9,0,0,10,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step41105 : Forces 14 118 11 [1,7,9,0,0,0,6,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step41106 : Forces 14 118 11 [1,7,9,0,0,0,6,0,10,4,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x6cd5a86ad25ca41caa678c41852082902),(545,p 0x6cd5a86ad254a41c9a278a41852082902),(364,p 0x6cd5a86ad254a41c99e68a41842082102),(182,p 0x1a294a)] ?_
  decide +kernel

theorem step41107 : Forces 14 118 11 [1,7,9,0,0,0,6,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step22009 : Forces 14 118 10 [1,7,9,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41102⟩, step41103⟩, step41104⟩, True.intro⟩, step41105⟩, step41106⟩, True.intro⟩, step41107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22010 : Forces 14 118 10 [1,7,0,9,0,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step41108 : Forces 14 118 11 [1,7,0,0,9,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step79206 : Forces 14 118 12 [1,7,10,0,9,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79207 : Forces 14 118 12 [1,7,10,11,9,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step79208 : Forces 14 118 12 [1,7,10,0,9,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step79209 : Forces 14 118 12 [1,7,10,0,9,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step79210 : Forces 14 118 12 [1,7,10,0,9,0,6,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e54831478a41852082902),(370,p 0x366ad435692a520e44731468a41842082102)] ?_
  decide +kernel

theorem step79211 : Forces 14 118 12 [1,7,10,0,9,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41109 : Forces 14 118 11 [1,7,10,0,9,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79207⟩, True.intro⟩, step79208⟩, True.intro⟩, step79209⟩, step79210⟩, True.intro⟩, step79211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41110 : Forces 14 118 11 [1,7,0,10,9,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step79212 : Forces 14 118 12 [1,7,0,0,9,10,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step79213 : Forces 14 118 12 [1,7,11,0,9,10,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step79214 : Forces 14 118 12 [1,7,0,11,9,10,6,0,0,4,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step127522 : Forces 14 118 13 [1,7,0,0,9,10,6,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127523 : Forces 14 118 13 [1,7,12,0,9,10,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step127524 : Forces 14 118 13 [1,7,0,12,9,10,6,11,0,4,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x366ad46ca4a0524e2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step127525 : Forces 14 118 13 [1,7,0,0,9,10,6,11,12,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127526 : Forces 14 118 13 [1,7,0,0,9,10,6,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79215 : Forces 14 118 12 [1,7,0,0,9,10,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127523⟩, step127524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127525⟩, True.intro⟩, step127526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79216 : Forces 14 118 12 [1,7,0,0,9,10,6,0,11,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e290610828f34518828c2),(172,p 0x1b356a1ab495290710830d2c418820c2)] ?_
  decide +kernel

theorem step79217 : Forces 14 118 12 [1,7,0,0,9,10,6,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step41111 : Forces 14 118 11 [1,7,0,0,9,10,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79213⟩, step79214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79215⟩, step79216⟩, True.intro⟩, step79217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79218 : Forces 14 118 12 [1,7,0,0,9,0,6,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step127527 : Forces 14 118 13 [1,7,11,0,9,0,6,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127528 : Forces 14 118 13 [1,7,11,12,9,0,6,10,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step127529 : Forces 14 118 13 [1,7,11,0,9,12,6,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step127530 : Forces 14 118 13 [1,7,11,0,9,0,6,10,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127531 : Forces 14 118 13 [1,7,11,0,9,0,6,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step79219 : Forces 14 118 12 [1,7,11,0,9,0,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127528⟩, True.intro⟩, step127529⟩, True.intro⟩, True.intro⟩, step127530⟩, True.intro⟩, step127531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79220 : Forces 14 118 12 [1,7,0,11,9,0,6,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step127532 : Forces 14 118 13 [1,7,0,0,9,11,6,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127533 : Forces 14 118 13 [1,7,12,0,9,11,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step127534 : Forces 14 118 13 [1,7,0,12,9,11,6,10,0,4,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x366ad46ca4a0524e2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step127535 : Forces 14 118 13 [1,7,0,0,9,11,6,10,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127536 : Forces 14 118 13 [1,7,0,0,9,11,6,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step79221 : Forces 14 118 12 [1,7,0,0,9,11,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127533⟩, step127534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127535⟩, True.intro⟩, step127536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79222 : Forces 14 118 12 [1,7,0,0,9,0,6,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79223 : Forces 14 118 12 [1,7,0,0,9,0,6,10,0,4,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step41112 : Forces 14 118 11 [1,7,0,0,9,0,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79219⟩, step79220⟩, True.intro⟩, step79221⟩, True.intro⟩, True.intro⟩, step79222⟩, True.intro⟩, step79223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41113 : Forces 14 118 11 [1,7,0,0,9,0,6,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41ca90628f34518828c2),(263,p 0x6cd5a86ad254a41c990628d2c518828c2),(264,p 0x6cd5a86ad254a41c88e628d2c418820c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step41114 : Forces 14 118 11 [1,7,0,0,9,0,6,0,0,4,10,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f2c518828c2),(357,p 0x154c941c88e628b24418820c2),(358,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step22011 : Forces 14 118 10 [1,7,0,0,9,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41109⟩, step41110⟩, True.intro⟩, step41111⟩, True.intro⟩, step41112⟩, step41113⟩, True.intro⟩, step41114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41115 : Forces 14 118 11 [1,7,0,0,0,9,6,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step79224 : Forces 14 118 12 [1,7,10,0,0,9,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step79225 : Forces 14 118 12 [1,7,10,11,0,9,6,0,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x366ad46d529071483111ca40c51852882942),(454,p 0xd9ab51754941c420c3c62902946),(455,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step127537 : Forces 14 118 13 [1,7,10,0,11,9,6,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127538 : Forces 14 118 13 [1,7,10,12,11,9,6,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a),(53,p 0x1b356a36c96838a418520a),(9,p 0x1b356a36c94838a418420a),(22,p 0x1b356a36b94838a418420a),(468,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(70,p 0x1b356a2ea948388418420a),(237,p 0xd9ab51554941c420c),(343,p 0xd9ab51554841c420c),(57,p 0x2a4210)] ?_
  decide +kernel

theorem step127539 : Forces 14 118 13 [1,7,10,0,11,9,6,12,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step127540 : Forces 14 118 13 [1,7,10,0,11,9,6,0,12,4,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x1b356a1ab495290714830841478c41852082902),(445,p 0x1b356a1ab495290712830841478a41842082102),(222,p 0xd9ab50d5a4a94838841868a41842082102)] ?_
  decide +kernel

theorem step127541 : Forces 14 118 13 [1,7,10,0,11,9,6,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79226 : Forces 14 118 12 [1,7,10,0,11,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127539⟩, step127540⟩, True.intro⟩, step127541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79227 : Forces 14 118 12 [1,7,10,0,0,9,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step79228 : Forces 14 118 12 [1,7,10,0,0,9,6,0,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79229 : Forces 14 118 12 [1,7,10,0,0,9,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41116 : Forces 14 118 11 [1,7,10,0,0,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79225⟩, step79226⟩, True.intro⟩, True.intro⟩, step79227⟩, step79228⟩, True.intro⟩, step79229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79230 : Forces 14 118 12 [1,7,0,10,0,9,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79231 : Forces 14 118 12 [1,7,11,10,0,9,6,0,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x366ad46d529071483111ca40c51852882942),(454,p 0xd9ab51754941c420c3c62902946),(455,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step79232 : Forces 14 118 12 [1,7,0,10,11,9,6,0,0,4,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step79233 : Forces 14 118 12 [1,7,0,10,0,9,6,11,0,4,0,3,2] [] Required := by
  refine priced 10003 [(182,p 0x366ad46ca4a0524e292622394834518828c2),(363,p 0x366ad464a4a0524e25262239482c418820c2),(182,p 0x1b356a2a525029272239482c418820c2),(728,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step79234 : Forces 14 118 12 [1,7,0,10,0,9,6,0,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79235 : Forces 14 118 12 [1,7,0,10,0,9,6,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step41117 : Forces 14 118 11 [1,7,0,10,0,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79231⟩, True.intro⟩, step79232⟩, True.intro⟩, True.intro⟩, step79233⟩, step79234⟩, True.intro⟩, step79235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79236 : Forces 14 118 12 [1,7,0,0,10,9,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step79237 : Forces 14 118 12 [1,7,11,0,10,9,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step79238 : Forces 14 118 12 [1,7,0,11,10,9,6,0,0,4,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step127542 : Forces 14 118 13 [1,7,0,0,10,9,6,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127543 : Forces 14 118 13 [1,7,12,0,10,9,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step127544 : Forces 14 118 13 [1,7,0,12,10,9,6,11,0,4,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x366ad46ca4a0524e2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step127545 : Forces 14 118 13 [1,7,0,0,10,9,6,11,12,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b40f34518828c2),(172,p 0x1b356a1ab48d2c418820c2)] ?_
  decide +kernel

theorem step127546 : Forces 14 118 13 [1,7,0,0,10,9,6,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79239 : Forces 14 118 12 [1,7,0,0,10,9,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127543⟩, step127544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127545⟩, True.intro⟩, step127546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79240 : Forces 14 118 12 [1,7,0,0,10,9,6,0,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79241 : Forces 14 118 12 [1,7,0,0,10,9,6,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step41118 : Forces 14 118 11 [1,7,0,0,10,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79237⟩, step79238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79239⟩, step79240⟩, True.intro⟩, step79241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79242 : Forces 14 118 12 [1,7,0,0,0,9,6,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step127547 : Forces 14 118 13 [1,7,11,0,0,9,6,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127548 : Forces 14 118 13 [1,7,11,12,0,9,6,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x1b356a36525029271493111ca40c51852882942),(953,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step158133 : Forces 14 118 14 [1,7,11,0,12,9,6,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158134 : Forces 14 118 14 [1,7,11,13,12,9,6,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step158135 : Forces 14 118 14 [1,7,11,0,12,9,6,10,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step158136 : Forces 14 118 14 [1,7,11,0,12,9,6,10,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127549 : Forces 14 118 13 [1,7,11,0,12,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158135⟩, True.intro⟩, step158136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127550 : Forces 14 118 13 [1,7,11,0,0,9,6,10,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127551 : Forces 14 118 13 [1,7,11,0,0,9,6,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step79243 : Forces 14 118 12 [1,7,11,0,0,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127548⟩, step127549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127550⟩, True.intro⟩, step127551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79244 : Forces 14 118 12 [1,7,0,11,0,9,6,10,0,4,0,3,2] [] Required := by
  refine priced 10003 [(182,p 0x366ad46ca4a0524e292622394834518828c2),(363,p 0x366ad464a4a0524e25262239482c418820c2),(182,p 0x1b356a2a525029272239482c418820c2),(728,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step127552 : Forces 14 118 13 [1,7,0,0,11,9,6,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127553 : Forces 14 118 13 [1,7,12,0,11,9,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step127554 : Forces 14 118 13 [1,7,0,12,11,9,6,10,0,4,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x366ad46ca4a0524e2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step127555 : Forces 14 118 13 [1,7,0,0,11,9,6,10,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127556 : Forces 14 118 13 [1,7,0,0,11,9,6,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step79245 : Forces 14 118 12 [1,7,0,0,11,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127553⟩, step127554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127555⟩, True.intro⟩, step127556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79246 : Forces 14 118 12 [1,7,0,0,0,9,6,10,11,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step79247 : Forces 14 118 12 [1,7,0,0,0,9,6,10,0,4,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step41119 : Forces 14 118 11 [1,7,0,0,0,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79243⟩, step79244⟩, step79245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79246⟩, True.intro⟩, step79247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41120 : Forces 14 118 11 [1,7,0,0,0,9,6,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step41121 : Forces 14 118 11 [1,7,0,0,0,9,6,0,0,4,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step22012 : Forces 14 118 10 [1,7,0,0,0,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41116⟩, step41117⟩, step41118⟩, True.intro⟩, True.intro⟩, step41119⟩, step41120⟩, True.intro⟩, step41121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22013 : Forces 14 118 10 [1,7,0,0,0,0,6,9,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step22014 : Forces 14 118 10 [1,7,0,0,0,0,6,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(690,p 0xd9ab50d5a4b94839544f34518828c2),(344,p 0xd9ab50d5a4a9483913cd2c418820c2),(345,p 0x34529418c6)] ?_
  decide +kernel

theorem step22015 : Forces 14 118 10 [1,7,0,0,0,0,6,0,0,4,9,3,2] [] Required := by
  refine priced 10002 [(517,p 0x36b94839344f34518828c2),(62,p 0x2ea92839144f2c518828c2),(27,p 0x2ea9283913cd2c518828c2),(418,p 0x2ea9283913cd24418820c2),(27,p 0x2e992838f3cd24418820c2),(10,p 0x26990838f34d1c318818c2),(99,p 0x26990838f34b1c318818c2),(275,p 0x26990838f3491c318818c2),(10,p 0x26990838d3491c318818c2),(79,p 0x134c841c69a48e18c4),(10,p 0x1344841c69648e18c4),(179,p 0x4c84206962108)] ?_
  decide +kernel

theorem step11838 : Forces 14 118 9 [1,7,0,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22009⟩, step22010⟩, step22011⟩, step22012⟩, True.intro⟩, step22013⟩, step22014⟩, True.intro⟩, step22015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4976 : Forces 14 118 8 [1,7,0,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11838
  decide +kernel

theorem step11839 : Forces 14 118 9 [1,0,7,0,0,0,6,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41122 : Forces 14 118 11 [1,8,7,0,0,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step41123 : Forces 14 118 11 [1,8,7,10,0,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8caa520e44f18a40a51852882942),(715,p 0x1b356a2aa9483913c62902946)] ?_
  decide +kernel

theorem step79248 : Forces 14 118 12 [1,8,7,0,10,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79249 : Forces 14 118 12 [1,8,7,11,10,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step127557 : Forces 14 118 13 [1,8,7,0,10,11,6,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127558 : Forces 14 118 13 [1,8,7,12,10,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step158137 : Forces 14 118 14 [1,8,7,0,10,11,6,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158138 : Forces 14 118 14 [1,8,7,13,10,11,6,12,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step158139 : Forces 14 118 14 [1,8,7,0,10,11,6,12,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158140 : Forces 14 118 14 [1,8,7,0,10,11,6,12,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127559 : Forces 14 118 13 [1,8,7,0,10,11,6,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158139⟩, True.intro⟩, step158140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127560 : Forces 14 118 13 [1,8,7,0,10,11,6,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127561 : Forces 14 118 13 [1,8,7,0,10,11,6,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step79250 : Forces 14 118 12 [1,8,7,0,10,11,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127559⟩, step127560⟩, True.intro⟩, step127561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79251 : Forces 14 118 12 [1,8,7,0,10,0,6,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44731458a41842082102)] ?_
  decide +kernel

theorem step79252 : Forces 14 118 12 [1,8,7,0,10,0,6,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step79253 : Forces 14 118 12 [1,8,7,0,10,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step41124 : Forces 14 118 11 [1,8,7,0,10,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79249⟩, True.intro⟩, step79250⟩, True.intro⟩, step79251⟩, step79252⟩, True.intro⟩, step79253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41125 : Forces 14 118 11 [1,8,7,0,0,10,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step41126 : Forces 14 118 11 [1,8,7,0,0,0,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step41127 : Forces 14 118 11 [1,8,7,0,0,0,6,0,10,4,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x6cd5a86ad25ca41caa678c41852082902),(545,p 0x6cd5a86ad254a41c9a278a41852082902),(364,p 0x6cd5a86ad254a41c99e68a41842082102),(182,p 0x1a294a)] ?_
  decide +kernel

theorem step41128 : Forces 14 118 11 [1,8,7,0,0,0,6,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step22016 : Forces 14 118 10 [1,8,7,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41123⟩, step41124⟩, step41125⟩, True.intro⟩, step41126⟩, step41127⟩, True.intro⟩, step41128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11840 : Forces 14 118 9 [1,8,7,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22016
  decide +kernel

theorem step11841 : Forces 14 118 9 [1,0,7,8,0,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c99e394818a3162882),(666,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step22017 : Forces 14 118 10 [1,0,7,0,8,0,6,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79254 : Forces 14 118 12 [1,9,7,0,8,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79255 : Forces 14 118 12 [1,9,7,11,8,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step79256 : Forces 14 118 12 [1,9,7,0,8,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step79257 : Forces 14 118 12 [1,9,7,0,8,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step79258 : Forces 14 118 12 [1,9,7,0,8,0,6,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e54831478a41852082902),(370,p 0x366ad435692a520e44731468a41842082102)] ?_
  decide +kernel

theorem step79259 : Forces 14 118 12 [1,9,7,0,8,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41129 : Forces 14 118 11 [1,9,7,0,8,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79255⟩, True.intro⟩, step79256⟩, True.intro⟩, step79257⟩, step79258⟩, True.intro⟩, step79259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22018 : Forces 14 118 10 [1,9,7,0,8,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41129
  decide +kernel

theorem step22019 : Forces 14 118 10 [1,0,7,9,8,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step22020 : Forces 14 118 10 [1,0,7,0,8,9,6,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step22021 : Forces 14 118 10 [1,0,7,0,8,0,6,9,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step22022 : Forces 14 118 10 [1,0,7,0,8,0,6,0,9,4,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step22023 : Forces 14 118 10 [1,0,7,0,8,0,6,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f1883162882),(2,p 0x1554941c88e628d1083122082),(2,p 0x4d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11842 : Forces 14 118 9 [1,0,7,0,8,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step22018⟩, True.intro⟩, step22019⟩, True.intro⟩, step22020⟩, True.intro⟩, step22021⟩, step22022⟩, True.intro⟩, step22023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11843 : Forces 14 118 9 [1,0,7,0,0,8,6,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554941c420c3cb1083122082),(333,p 0xd9ab5154c841c420c3cb10830e1882)] ?_
  decide +kernel

theorem step11844 : Forces 14 118 9 [1,0,7,0,0,0,6,8,0,4,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11845 : Forces 14 118 9 [1,0,7,0,0,0,6,0,8,4,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11846 : Forces 14 118 9 [1,0,7,0,0,0,6,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f1883162882),(2,p 0x2aa9283913cd1083122082),(2,p 0x9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4977 : Forces 14 118 8 [1,0,7,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11840⟩, True.intro⟩, step11841⟩, step11842⟩, step11843⟩, True.intro⟩, step11844⟩, step11845⟩, True.intro⟩, step11846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4978 : Forces 14 118 8 [1,0,0,7,0,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x1b356a36a9483934482905962882),(334,p 0x1b356a36a9483933c72905922082),(666,p 0x1b356a2aa9283913c62905922082)] ?_
  decide +kernel

theorem step11847 : Forces 14 118 9 [1,0,0,0,7,0,6,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839320c51e6962882),(2,p 0x1b356a2aa9283911cc51a4922082),(2,p 0x356b26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41130 : Forces 14 118 11 [1,8,0,0,7,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step79260 : Forces 14 118 12 [1,8,10,0,7,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79261 : Forces 14 118 12 [1,8,10,11,7,0,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step79262 : Forces 14 118 12 [1,8,10,0,7,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step127562 : Forces 14 118 13 [1,8,10,0,7,0,6,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127563 : Forces 14 118 13 [1,8,10,12,7,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step127564 : Forces 14 118 13 [1,8,10,0,7,12,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step127565 : Forces 14 118 13 [1,8,10,0,7,0,6,11,12,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad054931478c41852082902),(454,p 0xd9ab50d5a45ad04c831478c41852082902)] ?_
  decide +kernel

theorem step127566 : Forces 14 118 13 [1,8,10,0,7,0,6,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79263 : Forces 14 118 12 [1,8,10,0,7,0,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127563⟩, True.intro⟩, step127564⟩, True.intro⟩, True.intro⟩, step127565⟩, True.intro⟩, step127566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79264 : Forces 14 118 12 [1,8,10,0,7,0,6,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e54831478a41852082902),(370,p 0x366ad435692a520e44731468a41842082102)] ?_
  decide +kernel

theorem step79265 : Forces 14 118 12 [1,8,10,0,7,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41131 : Forces 14 118 11 [1,8,10,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79261⟩, True.intro⟩, step79262⟩, True.intro⟩, step79263⟩, step79264⟩, True.intro⟩, step79265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41132 : Forces 14 118 11 [1,8,0,10,7,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step41133 : Forces 14 118 11 [1,8,0,0,7,10,6,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x6cd5a8daa520e290610828f34518828c2),(513,p 0x6cd5a8daa520e250610828f34518828c2),(513,p 0x366ad4555210710830b24318818c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step41134 : Forces 14 118 11 [1,8,0,0,7,0,6,10,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step41135 : Forces 14 118 11 [1,8,0,0,7,0,6,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41ca90628f34518828c2),(263,p 0x6cd5a86ad254a41c990628d2c518828c2),(264,p 0x6cd5a86ad254a41c88e628d2c418820c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step41136 : Forces 14 118 11 [1,8,0,0,7,0,6,0,0,4,10,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f2c518828c2),(357,p 0x154c941c88e628b24418820c2),(358,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step22024 : Forces 14 118 10 [1,8,0,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41131⟩, step41132⟩, True.intro⟩, step41133⟩, True.intro⟩, step41134⟩, step41135⟩, True.intro⟩, step41136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11848 : Forces 14 118 9 [1,8,0,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22024
  decide +kernel

theorem step11849 : Forces 14 118 9 [1,0,8,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(625,p 0xd9ab51b54a41c990628f1883162882),(313,p 0xd9ab51954a41c890628d1483122082),(312,p 0xd9ab51554841c88e628b10830e1882),(312,p 0x21080a1082)] ?_
  decide +kernel

theorem step11850 : Forces 14 118 9 [1,0,0,8,7,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(787,p 0xd9ab51b5ca41c99062873106962882),(224,p 0xd9ab51754941c89062873105962882),(113,p 0x6cc5a8890838631838a1082)] ?_
  decide +kernel

theorem step11851 : Forces 14 118 9 [1,0,0,0,7,8,6,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0xd9ab51b6ca41c520c29052279a3082),(392,p 0xd9ab51b54a41c4a0c21051e6962882),(392,p 0x6cd5a8aa6420e21061648e1882),(98,p 0x366ad455121071238e1882),(393,p 0x38a1082)] ?_
  decide +kernel

theorem step11852 : Forces 14 118 9 [1,0,0,0,7,0,6,8,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11853 : Forces 14 118 9 [1,0,0,0,7,0,6,0,8,4,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11854 : Forces 14 118 9 [1,0,0,0,7,0,6,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839320c51e6962882),(2,p 0x2aa9283911cc51a4922082),(2,p 0x26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4979 : Forces 14 118 8 [1,0,0,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11848⟩, step11849⟩, step11850⟩, True.intro⟩, step11851⟩, True.intro⟩, step11852⟩, step11853⟩, True.intro⟩, step11854⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
