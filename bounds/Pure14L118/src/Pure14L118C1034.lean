import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22671 : Forces 14 118 10 [3,1,0,0,0,0,8,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step22672 : Forces 14 118 10 [3,1,9,0,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10001 [(513,p 0xd9ab51b54a41c8a268a41852082902),(256,p 0xd9ab51754a41c89e58a41852082102),(513,p 0xd9ab5154c941c89e58841842082102),(513,p 0x5ad64c84207962108),(513,p 0x4c84207962108),(513,p 0x1321081a294a),(256,p 0x294a)] ?_
  decide +kernel

theorem step22673 : Forces 14 118 10 [3,1,0,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step43038 : Forces 14 118 11 [3,1,0,0,9,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step43039 : Forces 14 118 11 [3,1,10,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daa520e44831478a41852082902),(527,p 0x6cd5a8baa520e44831468a41852082902),(1579,p 0x5ad64c8420318c),(526,p 0x318c)] ?_
  decide +kernel

theorem step43040 : Forces 14 118 11 [3,1,0,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x6cd5a8daa520e4c831441882c518828c2),(566,p 0x6cd5a8daa520e44831439882c518828c2),(189,p 0x6cd5a8baa4a0e44831439882c518820c2),(189,p 0x16b588420318c)] ?_
  decide +kernel

theorem step82296 : Forces 14 118 12 [3,1,0,0,9,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step159547 : Forces 14 118 14 [3,1,11,0,9,10,8,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step159548 : Forces 14 118 14 [3,1,11,13,9,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173198 : Forces 14 118 15 [3,1,11,0,9,10,8,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173199 : Forces 14 118 15 [3,1,11,14,9,10,8,13,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a5250)] ?_
  decide +kernel

theorem step173200 : Forces 14 118 15 [3,1,11,0,9,10,8,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step173201 : Forces 14 118 15 [3,1,11,0,9,10,8,13,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159549 : Forces 14 118 14 [3,1,11,0,9,10,8,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173200⟩, True.intro⟩, step173201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159550 : Forces 14 118 14 [3,1,11,0,9,10,8,0,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step159551 : Forces 14 118 14 [3,1,11,0,9,10,8,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step130679 : Forces 14 118 13 [3,1,11,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159549⟩, step159550⟩, True.intro⟩, step159551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82297 : Forces 14 118 12 [3,1,11,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130679
  decide +kernel

theorem step82298 : Forces 14 118 12 [3,1,0,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a948389418420a2c518828c2),(417,p 0xd9ab51554841c420c24418820c2)] ?_
  decide +kernel

theorem step82299 : Forces 14 118 12 [3,1,0,0,9,10,8,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82300 : Forces 14 118 12 [3,1,0,0,9,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 10000 [(541,p 0x366ad435692a520e250610828f2c518828c2),(540,p 0x366ad435692a520e250610828d2c518820c2),(270,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step82301 : Forces 14 118 12 [3,1,0,0,9,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step43041 : Forces 14 118 11 [3,1,0,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82297⟩, step82298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82299⟩, step82300⟩, True.intro⟩, step82301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82302 : Forces 14 118 12 [3,1,0,0,9,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step82303 : Forces 14 118 12 [3,1,11,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step82304 : Forces 14 118 12 [3,1,0,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step130680 : Forces 14 118 13 [3,1,0,0,9,11,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173202 : Forces 14 118 15 [3,1,12,0,9,11,8,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173203 : Forces 14 118 15 [3,1,12,14,9,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step173204 : Forces 14 118 15 [3,1,12,0,9,11,8,10,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173205 : Forces 14 118 15 [3,1,12,0,9,11,8,10,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159552 : Forces 14 118 14 [3,1,12,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173204⟩, True.intro⟩, step173205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130681 : Forces 14 118 13 [3,1,12,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159552
  decide +kernel

theorem step130682 : Forces 14 118 13 [3,1,0,12,9,11,8,10,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130683 : Forces 14 118 13 [3,1,0,0,9,11,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130684 : Forces 14 118 13 [3,1,0,0,9,11,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82305 : Forces 14 118 12 [3,1,0,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130681⟩, step130682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130683⟩, True.intro⟩, step130684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82306 : Forces 14 118 12 [3,1,0,0,9,0,8,10,11,6,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step82307 : Forces 14 118 12 [3,1,0,0,9,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step43042 : Forces 14 118 11 [3,1,0,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82303⟩, step82304⟩, True.intro⟩, step82305⟩, True.intro⟩, True.intro⟩, step82306⟩, True.intro⟩, step82307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43043 : Forces 14 118 11 [3,1,0,0,9,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step43044 : Forces 14 118 11 [3,1,0,0,9,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22674 : Forces 14 118 10 [3,1,0,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43039⟩, step43040⟩, True.intro⟩, step43041⟩, True.intro⟩, step43042⟩, step43043⟩, True.intro⟩, step43044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43045 : Forces 14 118 11 [3,1,0,0,0,9,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step43046 : Forces 14 118 11 [3,1,10,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa420e21061e58841842082102),(1428,p 0x16b59521081a2108),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step43047 : Forces 14 118 11 [3,1,0,10,0,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step82308 : Forces 14 118 12 [3,1,0,0,10,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step159553 : Forces 14 118 14 [3,1,11,0,10,9,8,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step159554 : Forces 14 118 14 [3,1,11,13,10,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173206 : Forces 14 118 15 [3,1,11,0,10,9,8,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173207 : Forces 14 118 15 [3,1,11,14,10,9,8,13,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a5250)] ?_
  decide +kernel

theorem step173208 : Forces 14 118 15 [3,1,11,0,10,9,8,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step173209 : Forces 14 118 15 [3,1,11,0,10,9,8,13,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159555 : Forces 14 118 14 [3,1,11,0,10,9,8,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173208⟩, True.intro⟩, step173209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159556 : Forces 14 118 14 [3,1,11,0,10,9,8,0,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step159557 : Forces 14 118 14 [3,1,11,0,10,9,8,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step130685 : Forces 14 118 13 [3,1,11,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159555⟩, step159556⟩, True.intro⟩, step159557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82309 : Forces 14 118 12 [3,1,11,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130685
  decide +kernel

theorem step82310 : Forces 14 118 12 [3,1,0,11,10,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a948389418420a2c518828c2),(417,p 0xd9ab51554841c420c24418820c2)] ?_
  decide +kernel

theorem step82311 : Forces 14 118 12 [3,1,0,0,10,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82312 : Forces 14 118 12 [3,1,0,0,10,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step82313 : Forces 14 118 12 [3,1,0,0,10,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step43048 : Forces 14 118 11 [3,1,0,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82309⟩, step82310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82311⟩, step82312⟩, True.intro⟩, step82313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82314 : Forces 14 118 12 [3,1,0,0,0,9,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step82315 : Forces 14 118 12 [3,1,11,0,0,9,8,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step82316 : Forces 14 118 12 [3,1,0,11,0,9,8,10,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad46ca4a0524e25262239482c518828c2),(666,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step130686 : Forces 14 118 13 [3,1,0,0,11,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173210 : Forces 14 118 15 [3,1,12,0,11,9,8,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173211 : Forces 14 118 15 [3,1,12,14,11,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step173212 : Forces 14 118 15 [3,1,12,0,11,9,8,10,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173213 : Forces 14 118 15 [3,1,12,0,11,9,8,10,0,6,14,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step159558 : Forces 14 118 14 [3,1,12,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173212⟩, True.intro⟩, step173213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130687 : Forces 14 118 13 [3,1,12,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159558
  decide +kernel

theorem step130688 : Forces 14 118 13 [3,1,0,12,11,9,8,10,0,6,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130689 : Forces 14 118 13 [3,1,0,0,11,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130690 : Forces 14 118 13 [3,1,0,0,11,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step82317 : Forces 14 118 12 [3,1,0,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130687⟩, step130688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130689⟩, True.intro⟩, step130690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82318 : Forces 14 118 12 [3,1,0,0,0,9,8,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step82319 : Forces 14 118 12 [3,1,0,0,0,9,8,10,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step43049 : Forces 14 118 11 [3,1,0,0,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82315⟩, step82316⟩, step82317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82318⟩, True.intro⟩, step82319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43050 : Forces 14 118 11 [3,1,0,0,0,9,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44d2c518828c2)] ?_
  decide +kernel

theorem step43051 : Forces 14 118 11 [3,1,0,0,0,9,8,0,0,6,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step22675 : Forces 14 118 10 [3,1,0,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43046⟩, step43047⟩, step43048⟩, True.intro⟩, True.intro⟩, step43049⟩, step43050⟩, True.intro⟩, step43051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43052 : Forces 14 118 11 [3,1,0,0,0,0,8,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step43053 : Forces 14 118 11 [3,1,10,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c89e68841842082102),(834,p 0x6cd5a8a94940949c89e58841842082102),(833,p 0x94a46962108)] ?_
  decide +kernel

theorem step43054 : Forces 14 118 11 [3,1,0,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step82320 : Forces 14 118 12 [3,1,0,0,10,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step82321 : Forces 14 118 12 [3,1,11,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step82322 : Forces 14 118 12 [3,1,0,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step130691 : Forces 14 118 13 [3,1,0,0,10,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173214 : Forces 14 118 15 [3,1,12,0,10,11,8,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173215 : Forces 14 118 15 [3,1,12,14,10,11,8,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step173216 : Forces 14 118 15 [3,1,12,0,10,11,8,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step173217 : Forces 14 118 15 [3,1,12,0,10,11,8,9,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step159559 : Forces 14 118 14 [3,1,12,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173216⟩, True.intro⟩, step173217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130692 : Forces 14 118 13 [3,1,12,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159559
  decide +kernel

theorem step130693 : Forces 14 118 13 [3,1,0,12,10,11,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130694 : Forces 14 118 13 [3,1,0,0,10,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step130695 : Forces 14 118 13 [3,1,0,0,10,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82323 : Forces 14 118 12 [3,1,0,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130692⟩, step130693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130694⟩, True.intro⟩, step130695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82324 : Forces 14 118 12 [3,1,0,0,10,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step82325 : Forces 14 118 12 [3,1,0,0,10,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step43055 : Forces 14 118 11 [3,1,0,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82321⟩, step82322⟩, True.intro⟩, step82323⟩, True.intro⟩, True.intro⟩, step82324⟩, True.intro⟩, step82325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82326 : Forces 14 118 12 [3,1,0,0,0,10,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step82327 : Forces 14 118 12 [3,1,11,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad45ca4a0524e25262268a41852082902),(1,p 0x1b356a2a525029271e68841842082102),(1,p 0x1b356a2a525029271e58841842082102),(1,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step82328 : Forces 14 118 12 [3,1,0,11,0,10,8,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x366ad464a4a0524e25262239482c518820c2),(715,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step130696 : Forces 14 118 13 [3,1,0,0,11,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130697 : Forces 14 118 13 [3,1,12,0,11,10,8,9,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41852082102),(1,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step130698 : Forces 14 118 13 [3,1,0,12,11,10,8,9,0,6,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130699 : Forces 14 118 13 [3,1,0,0,11,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step130700 : Forces 14 118 13 [3,1,0,0,11,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step82329 : Forces 14 118 12 [3,1,0,0,11,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130697⟩, step130698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130699⟩, True.intro⟩, step130700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82330 : Forces 14 118 12 [3,1,0,0,0,10,8,9,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step82331 : Forces 14 118 12 [3,1,0,0,0,10,8,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step43056 : Forces 14 118 11 [3,1,0,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82327⟩, step82328⟩, step82329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82330⟩, True.intro⟩, step82331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43057 : Forces 14 118 11 [3,1,0,0,0,0,8,9,10,6,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x366ad4356916b4154cf2c518828c2),(833,p 0x366ad4356916b41544d2c518828c2),(333,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step43058 : Forces 14 118 11 [3,1,0,0,0,0,8,9,0,6,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22676 : Forces 14 118 10 [3,1,0,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43053⟩, step43054⟩, step43055⟩, step43056⟩, True.intro⟩, True.intro⟩, step43057⟩, True.intro⟩, step43058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22677 : Forces 14 118 10 [3,1,0,0,0,0,8,0,9,6,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step22678 : Forces 14 118 10 [3,1,0,0,0,0,8,0,0,6,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x36b94839344f34518828c2),(62,p 0x2ea92839144f2c518828c2),(27,p 0x2ea9283913cd2c518828c2),(418,p 0x2ea9283913cd24418820c2),(27,p 0x2e992838f3cd24418820c2),(10,p 0x26990838f34d1c318818c2),(99,p 0x26990838f34b1c318818c2),(275,p 0x26990838f3491c318818c2),(10,p 0x26990838d3491c318818c2),(79,p 0x134c841c69a48e18c4),(10,p 0x1344841c69648e18c4),(179,p 0x4c84206962108)] ?_
  decide +kernel

theorem step12172 : Forces 14 118 9 [3,1,0,0,0,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step22671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22672⟩, step22673⟩, step22674⟩, step22675⟩, True.intro⟩, step22676⟩, step22677⟩, True.intro⟩, step22678⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
