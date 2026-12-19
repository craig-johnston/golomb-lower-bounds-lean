import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22998 : Forces 13 101 9 [1,2,0,0,0,0,0,7,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step22999 : Forces 13 101 9 [1,2,8,0,0,0,0,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x3262922d482699e68a41852082902),(1,p 0xa52889a294a)] ?_
  decide +kernel

theorem step102254 : Forces 13 101 11 [1,2,0,8,0,0,0,7,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step102255 : Forces 13 101 11 [1,2,10,8,0,0,0,7,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step102256 : Forces 13 101 11 [1,2,0,8,10,0,0,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168389 : Forces 13 101 12 [1,2,0,8,0,10,0,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168390 : Forces 13 101 12 [1,2,11,8,0,10,0,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168391 : Forces 13 101 12 [1,2,0,8,11,10,0,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255697 : Forces 13 101 13 [1,2,0,8,0,10,11,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255698 : Forces 13 101 13 [1,2,12,8,0,10,11,7,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step404453 : Forces 13 101 15 [1,2,0,8,12,10,11,7,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404454 : Forces 13 101 15 [1,2,14,8,12,10,11,7,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404455 : Forces 13 101 15 [1,2,0,8,12,10,11,7,6,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step350127 : Forces 13 101 14 [1,2,0,8,12,10,11,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step404453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255699 : Forces 13 101 13 [1,2,0,8,12,10,11,7,6,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350127
  decide +kernel

theorem step255700 : Forces 13 101 13 [1,2,0,8,0,10,11,7,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168392 : Forces 13 101 12 [1,2,0,8,0,10,11,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255698⟩, True.intro⟩, step255699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168393 : Forces 13 101 12 [1,2,0,8,0,10,0,7,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102257 : Forces 13 101 11 [1,2,0,8,0,10,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168390⟩, True.intro⟩, step168391⟩, True.intro⟩, step168392⟩, True.intro⟩, True.intro⟩, step168393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168394 : Forces 13 101 12 [1,2,0,8,0,0,10,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168395 : Forces 13 101 12 [1,2,11,8,0,0,10,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168396 : Forces 13 101 12 [1,2,0,8,11,0,10,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step255701 : Forces 13 101 13 [1,2,0,8,0,11,10,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255702 : Forces 13 101 13 [1,2,12,8,0,11,10,7,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255703 : Forces 13 101 13 [1,2,0,8,12,11,10,7,6,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255704 : Forces 13 101 13 [1,2,0,8,0,11,10,7,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168397 : Forces 13 101 12 [1,2,0,8,0,11,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255702⟩, True.intro⟩, step255703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168398 : Forces 13 101 12 [1,2,0,8,0,0,10,7,6,11,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102258 : Forces 13 101 11 [1,2,0,8,0,0,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168395⟩, True.intro⟩, step168396⟩, step168397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102259 : Forces 13 101 11 [1,2,0,8,0,0,0,7,6,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step51374 : Forces 13 101 10 [1,2,0,8,0,0,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step102254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102255⟩, True.intro⟩, step102256⟩, step102257⟩, step102258⟩, True.intro⟩, True.intro⟩, step102259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23000 : Forces 13 101 9 [1,2,0,8,0,0,0,7,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51374
  decide +kernel

theorem step102260 : Forces 13 101 11 [1,2,0,0,8,0,0,7,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step102261 : Forces 13 101 11 [1,2,10,0,8,0,0,7,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step102262 : Forces 13 101 11 [1,2,0,10,8,0,0,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168399 : Forces 13 101 12 [1,2,0,0,8,10,0,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168400 : Forces 13 101 12 [1,2,11,0,8,10,0,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168401 : Forces 13 101 12 [1,2,0,11,8,10,0,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step168402 : Forces 13 101 12 [1,2,0,0,8,10,11,7,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168403 : Forces 13 101 12 [1,2,0,0,8,10,0,7,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step102263 : Forces 13 101 11 [1,2,0,0,8,10,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168400⟩, step168401⟩, True.intro⟩, True.intro⟩, step168402⟩, True.intro⟩, True.intro⟩, step168403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102264 : Forces 13 101 11 [1,2,0,0,8,0,10,7,6,0,4,5] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step102265 : Forces 13 101 11 [1,2,0,0,8,0,0,7,6,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step51375 : Forces 13 101 10 [1,2,0,0,8,0,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step102260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102261⟩, step102262⟩, True.intro⟩, step102263⟩, step102264⟩, True.intro⟩, True.intro⟩, step102265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23001 : Forces 13 101 9 [1,2,0,0,8,0,0,7,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51375
  decide +kernel

theorem step102266 : Forces 13 101 11 [1,2,0,0,0,8,0,7,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102267 : Forces 13 101 11 [1,2,10,0,0,8,0,7,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step168404 : Forces 13 101 12 [1,2,0,10,0,8,0,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168405 : Forces 13 101 12 [1,2,11,10,0,8,0,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255705 : Forces 13 101 13 [1,2,0,10,11,8,0,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255706 : Forces 13 101 13 [1,2,12,10,11,8,0,7,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step255707 : Forces 13 101 13 [1,2,0,10,11,8,12,7,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255708 : Forces 13 101 13 [1,2,0,10,11,8,0,7,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168406 : Forces 13 101 12 [1,2,0,10,11,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255707⟩, True.intro⟩, True.intro⟩, step255708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255709 : Forces 13 101 13 [1,2,0,10,0,8,11,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255710 : Forces 13 101 13 [1,2,12,10,0,8,11,7,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404456 : Forces 13 101 15 [1,2,0,10,12,8,11,7,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404457 : Forces 13 101 15 [1,2,14,10,12,8,11,7,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step404458 : Forces 13 101 15 [1,2,0,10,12,8,11,7,6,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step350128 : Forces 13 101 14 [1,2,0,10,12,8,11,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step404456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255711 : Forces 13 101 13 [1,2,0,10,12,8,11,7,6,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350128
  decide +kernel

theorem step255712 : Forces 13 101 13 [1,2,0,10,0,8,11,7,6,12,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168407 : Forces 13 101 12 [1,2,0,10,0,8,11,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255710⟩, True.intro⟩, step255711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168408 : Forces 13 101 12 [1,2,0,10,0,8,0,7,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102268 : Forces 13 101 11 [1,2,0,10,0,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168405⟩, True.intro⟩, step168406⟩, True.intro⟩, step168407⟩, True.intro⟩, True.intro⟩, step168408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168409 : Forces 13 101 12 [1,2,0,0,10,8,0,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168410 : Forces 13 101 12 [1,2,11,0,10,8,0,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255713 : Forces 13 101 13 [1,2,0,11,10,8,0,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255714 : Forces 13 101 13 [1,2,12,11,10,8,0,7,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step404459 : Forces 13 101 15 [1,2,0,11,10,8,12,7,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404460 : Forces 13 101 15 [1,2,14,11,10,8,12,7,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step404461 : Forces 13 101 15 [1,2,0,11,10,8,12,7,6,14,4,5] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step350129 : Forces 13 101 14 [1,2,0,11,10,8,12,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step404459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255715 : Forces 13 101 13 [1,2,0,11,10,8,12,7,6,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350129
  decide +kernel

theorem step255716 : Forces 13 101 13 [1,2,0,11,10,8,0,7,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168411 : Forces 13 101 12 [1,2,0,11,10,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255715⟩, True.intro⟩, True.intro⟩, step255716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168412 : Forces 13 101 12 [1,2,0,0,10,8,11,7,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168413 : Forces 13 101 12 [1,2,0,0,10,8,0,7,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step102269 : Forces 13 101 11 [1,2,0,0,10,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168410⟩, step168411⟩, True.intro⟩, True.intro⟩, step168412⟩, True.intro⟩, True.intro⟩, step168413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168414 : Forces 13 101 12 [1,2,0,0,0,8,10,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168415 : Forces 13 101 12 [1,2,11,0,0,8,10,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255717 : Forces 13 101 13 [1,2,0,11,0,8,10,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255718 : Forces 13 101 13 [1,2,12,11,0,8,10,7,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255719 : Forces 13 101 13 [1,2,0,11,12,8,10,7,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255720 : Forces 13 101 13 [1,2,0,11,0,8,10,7,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168416 : Forces 13 101 12 [1,2,0,11,0,8,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255718⟩, True.intro⟩, step255719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255721 : Forces 13 101 13 [1,2,0,0,11,8,10,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255722 : Forces 13 101 13 [1,2,12,0,11,8,10,7,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255723 : Forces 13 101 13 [1,2,0,12,11,8,10,7,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255724 : Forces 13 101 13 [1,2,0,0,11,8,10,7,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168417 : Forces 13 101 12 [1,2,0,0,11,8,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255722⟩, step255723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168418 : Forces 13 101 12 [1,2,0,0,0,8,10,7,6,11,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102270 : Forces 13 101 11 [1,2,0,0,0,8,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168415⟩, step168416⟩, step168417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102271 : Forces 13 101 11 [1,2,0,0,0,8,0,7,6,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51376 : Forces 13 101 10 [1,2,0,0,0,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step102266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102267⟩, step102268⟩, step102269⟩, True.intro⟩, step102270⟩, True.intro⟩, True.intro⟩, step102271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23002 : Forces 13 101 9 [1,2,0,0,0,8,0,7,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51376
  decide +kernel

theorem step102272 : Forces 13 101 11 [1,2,0,0,0,0,8,7,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step102273 : Forces 13 101 11 [1,2,10,0,0,0,8,7,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step168419 : Forces 13 101 12 [1,2,0,10,0,0,8,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168420 : Forces 13 101 12 [1,2,11,10,0,0,8,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168421 : Forces 13 101 12 [1,2,0,10,11,0,8,7,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step255725 : Forces 13 101 13 [1,2,0,10,0,11,8,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255726 : Forces 13 101 13 [1,2,12,10,0,11,8,7,6,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404462 : Forces 13 101 15 [1,2,0,10,12,11,8,7,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404463 : Forces 13 101 15 [1,2,14,10,12,11,8,7,6,0,4,5] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step404464 : Forces 13 101 15 [1,2,0,10,12,11,8,7,6,14,4,5] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step350130 : Forces 13 101 14 [1,2,0,10,12,11,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step404462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255727 : Forces 13 101 13 [1,2,0,10,12,11,8,7,6,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350130
  decide +kernel

theorem step255728 : Forces 13 101 13 [1,2,0,10,0,11,8,7,6,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168422 : Forces 13 101 12 [1,2,0,10,0,11,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255726⟩, True.intro⟩, step255727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168423 : Forces 13 101 12 [1,2,0,10,0,0,8,7,6,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102274 : Forces 13 101 11 [1,2,0,10,0,0,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168420⟩, True.intro⟩, step168421⟩, step168422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102275 : Forces 13 101 11 [1,2,0,0,10,0,8,7,6,0,4,5] [] Required := by
  refine priced 9999 [(476,p 0x19314918a40b51c992628f2c518828c2),(476,p 0x19314918a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step168424 : Forces 13 101 12 [1,2,0,0,0,10,8,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168425 : Forces 13 101 12 [1,2,11,0,0,10,8,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255729 : Forces 13 101 13 [1,2,0,11,0,10,8,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255730 : Forces 13 101 13 [1,2,12,11,0,10,8,7,6,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404465 : Forces 13 101 15 [1,2,0,11,12,10,8,7,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404466 : Forces 13 101 15 [1,2,14,11,12,10,8,7,6,0,4,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step404467 : Forces 13 101 15 [1,2,0,11,12,10,8,7,6,14,4,5] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step350131 : Forces 13 101 14 [1,2,0,11,12,10,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step404465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255731 : Forces 13 101 13 [1,2,0,11,12,10,8,7,6,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350131
  decide +kernel

theorem step255732 : Forces 13 101 13 [1,2,0,11,0,10,8,7,6,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168426 : Forces 13 101 12 [1,2,0,11,0,10,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step255729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255730⟩, True.intro⟩, step255731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168427 : Forces 13 101 12 [1,2,0,0,11,10,8,7,6,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step168428 : Forces 13 101 12 [1,2,0,0,0,10,8,7,6,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102276 : Forces 13 101 11 [1,2,0,0,0,10,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step168424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168425⟩, step168426⟩, step168427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102277 : Forces 13 101 11 [1,2,0,0,0,0,8,7,6,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step51377 : Forces 13 101 10 [1,2,0,0,0,0,8,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step102272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102273⟩, step102274⟩, step102275⟩, step102276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23003 : Forces 13 101 9 [1,2,0,0,0,0,8,7,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51377
  decide +kernel

theorem step23004 : Forces 13 101 9 [1,2,0,0,0,0,0,7,6,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10667 : Forces 13 101 8 [1,2,0,0,0,0,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step22998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22999⟩, step23000⟩, step23001⟩, step23002⟩, step23003⟩, True.intro⟩, True.intro⟩, step23004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10668 : Forces 13 101 8 [1,2,0,0,0,0,0,0,6,7,4,5] [] Required := by
  refine priced 9999 [(588,p 0x1955144f2c518820c2),(588,p 0x154513cd24418820c2),(589,p 0x1144f34b1c318818c2)] ?_
  decide +kernel

theorem step10669 : Forces 13 101 8 [1,2,0,0,0,0,0,0,0,6,4,5] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step10670 : Forces 13 101 8 [1,2,7,0,0,0,0,0,0,6,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step23005 : Forces 13 101 9 [1,2,0,7,0,0,0,0,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step23006 : Forces 13 101 9 [1,2,8,7,0,0,0,0,0,6,4,5] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step23007 : Forces 13 101 9 [1,2,0,7,8,0,0,0,0,6,4,5] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step23008 : Forces 13 101 9 [1,2,0,7,0,8,0,0,0,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step168429 : Forces 13 101 12 [1,2,0,7,0,0,8,0,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step168430 : Forces 13 101 12 [1,2,11,7,0,0,8,0,0,6,4,5] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step255733 : Forces 13 101 13 [1,2,0,7,11,0,8,0,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255734 : Forces 13 101 13 [1,2,12,7,11,0,8,0,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350132 : Forces 13 101 14 [1,2,0,7,11,12,8,0,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step350133 : Forces 13 101 14 [1,2,13,7,11,12,8,0,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404468 : Forces 13 101 15 [1,2,0,7,11,12,8,13,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404469 : Forces 13 101 15 [1,2,14,7,11,12,8,13,0,6,4,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step404470 : Forces 13 101 15 [1,2,0,7,11,12,8,13,14,6,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step350134 : Forces 13 101 14 [1,2,0,7,11,12,8,13,0,6,4,5] [] Required := by
  refine splitGap ?_ step404468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350135 : Forces 13 101 14 [1,2,0,7,11,12,8,0,13,6,4,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step255735 : Forces 13 101 13 [1,2,0,7,11,12,8,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step350132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350134⟩, step350135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350136 : Forces 13 101 14 [1,2,0,7,11,0,8,12,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350137 : Forces 13 101 14 [1,2,13,7,11,0,8,12,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404471 : Forces 13 101 15 [1,2,0,7,11,13,8,12,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404472 : Forces 13 101 15 [1,2,14,7,11,13,8,12,0,6,4,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step404473 : Forces 13 101 15 [1,2,0,7,11,13,8,12,14,6,4,5] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step350138 : Forces 13 101 14 [1,2,0,7,11,13,8,12,0,6,4,5] [] Required := by
  refine splitGap ?_ step404471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350139 : Forces 13 101 14 [1,2,0,7,11,0,8,12,13,6,4,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step255736 : Forces 13 101 13 [1,2,0,7,11,0,8,12,0,6,4,5] [] Required := by
  refine splitGap ?_ step350136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350137⟩, True.intro⟩, True.intro⟩, step350138⟩, True.intro⟩, True.intro⟩, step350139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255737 : Forces 13 101 13 [1,2,0,7,11,0,8,0,12,6,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step168431 : Forces 13 101 12 [1,2,0,7,11,0,8,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step255733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255734⟩, True.intro⟩, True.intro⟩, step255735⟩, True.intro⟩, step255736⟩, step255737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255738 : Forces 13 101 13 [1,2,0,7,0,11,8,0,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step255739 : Forces 13 101 13 [1,2,12,7,0,11,8,0,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step255740 : Forces 13 101 13 [1,2,0,7,12,11,8,0,0,6,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step350140 : Forces 13 101 14 [1,2,0,7,0,11,8,12,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350141 : Forces 13 101 14 [1,2,13,7,0,11,8,12,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350142 : Forces 13 101 14 [1,2,0,7,13,11,8,12,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350143 : Forces 13 101 14 [1,2,0,7,0,11,8,12,13,6,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step255741 : Forces 13 101 13 [1,2,0,7,0,11,8,12,0,6,4,5] [] Required := by
  refine splitGap ?_ step350140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350141⟩, True.intro⟩, step350142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255742 : Forces 13 101 13 [1,2,0,7,0,11,8,0,12,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1321071a294824418820c2),(5000,p 0x8420294a)] ?_
  decide +kernel

theorem step168432 : Forces 13 101 12 [1,2,0,7,0,11,8,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step255738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255739⟩, True.intro⟩, step255740⟩, True.intro⟩, True.intro⟩, step255741⟩, step255742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255743 : Forces 13 101 13 [1,2,0,7,0,0,8,11,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step255744 : Forces 13 101 13 [1,2,12,7,0,0,8,11,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step255745 : Forces 13 101 13 [1,2,0,7,12,0,8,11,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step350144 : Forces 13 101 14 [1,2,0,7,0,12,8,11,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350145 : Forces 13 101 14 [1,2,13,7,0,12,8,11,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350146 : Forces 13 101 14 [1,2,0,7,13,12,8,11,0,6,4,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step350147 : Forces 13 101 14 [1,2,0,7,0,12,8,11,13,6,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step255746 : Forces 13 101 13 [1,2,0,7,0,12,8,11,0,6,4,5] [] Required := by
  refine splitGap ?_ step350144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350145⟩, True.intro⟩, step350146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255747 : Forces 13 101 13 [1,2,0,7,0,0,8,11,12,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step168433 : Forces 13 101 12 [1,2,0,7,0,0,8,11,0,6,4,5] [] Required := by
  refine splitGap ?_ step255743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255744⟩, True.intro⟩, step255745⟩, step255746⟩, True.intro⟩, True.intro⟩, step255747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168434 : Forces 13 101 12 [1,2,0,7,0,0,8,0,11,6,4,5] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step102278 : Forces 13 101 11 [1,2,0,7,0,0,8,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step168429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168430⟩, True.intro⟩, step168431⟩, step168432⟩, True.intro⟩, step168433⟩, step168434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51378 : Forces 13 101 10 [1,2,0,7,0,0,8,0,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step102278
  decide +kernel

theorem step23009 : Forces 13 101 9 [1,2,0,7,0,0,8,0,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step51378
  decide +kernel

theorem step23010 : Forces 13 101 9 [1,2,0,7,0,0,0,8,0,6,4,5] [] Required := by
  refine priced 33 [(1,p 0x1931282689e31482c518828c2),(2,p 0x192d282689a314824418820c2),(2,p 0x1725282279a294824418820c2),(11,p 0x79a294a)] ?_
  decide +kernel

theorem step23011 : Forces 13 101 9 [1,2,0,7,0,0,0,0,8,6,4,5] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10671 : Forces 13 101 8 [1,2,0,7,0,0,0,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step23005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23006⟩, True.intro⟩, step23007⟩, step23008⟩, step23009⟩, step23010⟩, step23011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23012 : Forces 13 101 9 [1,2,0,0,7,0,0,0,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23013 : Forces 13 101 9 [1,2,8,0,7,0,0,0,0,6,4,5] [] Required := by
  refine collision 1 3 9 11 10 ?_
  decide +kernel

theorem step23014 : Forces 13 101 9 [1,2,0,8,7,0,0,0,0,6,4,5] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step23015 : Forces 13 101 9 [1,2,0,0,7,8,0,0,0,6,4,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step23016 : Forces 13 101 9 [1,2,0,0,7,0,8,0,0,6,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x1744841c78c628b1c318818c2),(3334,p 0x84202108)] ?_
  decide +kernel

theorem step168435 : Forces 13 101 12 [1,2,0,0,7,0,0,8,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step168436 : Forces 13 101 12 [1,2,11,0,7,0,0,8,0,6,4,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step255748 : Forces 13 101 13 [1,2,0,11,7,0,0,8,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step255749 : Forces 13 101 13 [1,2,12,11,7,0,0,8,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350148 : Forces 13 101 14 [1,2,0,11,7,12,0,8,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350149 : Forces 13 101 14 [1,2,13,11,7,12,0,8,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404474 : Forces 13 101 15 [1,2,0,11,7,12,13,8,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404475 : Forces 13 101 15 [1,2,14,11,7,12,13,8,0,6,4,5] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step404476 : Forces 13 101 15 [1,2,0,11,7,12,13,8,14,6,4,5] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step350150 : Forces 13 101 14 [1,2,0,11,7,12,13,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step404474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350151 : Forces 13 101 14 [1,2,0,11,7,12,0,8,13,6,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step255750 : Forces 13 101 13 [1,2,0,11,7,12,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step350148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350150⟩, True.intro⟩, step350151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350152 : Forces 13 101 14 [1,2,0,11,7,0,12,8,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350153 : Forces 13 101 14 [1,2,13,11,7,0,12,8,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step350154 : Forces 13 101 14 [1,2,0,11,7,13,12,8,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step350155 : Forces 13 101 14 [1,2,0,11,7,0,12,8,13,6,4,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step255751 : Forces 13 101 13 [1,2,0,11,7,0,12,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step350152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350153⟩, True.intro⟩, True.intro⟩, step350154⟩, True.intro⟩, True.intro⟩, step350155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255752 : Forces 13 101 13 [1,2,0,11,7,0,0,8,12,6,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step168437 : Forces 13 101 12 [1,2,0,11,7,0,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step255748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255749⟩, True.intro⟩, True.intro⟩, step255750⟩, step255751⟩, True.intro⟩, step255752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255753 : Forces 13 101 13 [1,2,0,0,7,11,0,8,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step255754 : Forces 13 101 13 [1,2,12,0,7,11,0,8,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step350156 : Forces 13 101 14 [1,2,0,12,7,11,0,8,0,6,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350157 : Forces 13 101 14 [1,2,13,12,7,11,0,8,0,6,4,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404477 : Forces 13 101 15 [1,2,0,12,7,11,13,8,0,6,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404478 : Forces 13 101 15 [1,2,14,12,7,11,13,8,0,6,4,5] [] Required := by
  refine priced 4 [(1,p 0x2a4a50),(1,p 0x4a52)] ?_
  decide +kernel

theorem step404479 : Forces 13 101 15 [1,2,0,12,7,11,13,8,14,6,4,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step350158 : Forces 13 101 14 [1,2,0,12,7,11,13,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step404477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350159 : Forces 13 101 14 [1,2,0,12,7,11,0,8,13,6,4,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step255755 : Forces 13 101 13 [1,2,0,12,7,11,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step350156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350158⟩, True.intro⟩, step350159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255756 : Forces 13 101 13 [1,2,0,0,7,11,12,8,0,6,4,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step255757 : Forces 13 101 13 [1,2,0,0,7,11,0,8,12,6,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168438 : Forces 13 101 12 [1,2,0,0,7,11,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step255753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255754⟩, step255755⟩, True.intro⟩, True.intro⟩, step255756⟩, True.intro⟩, step255757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255758 : Forces 13 101 13 [1,2,0,0,7,0,11,8,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step255759 : Forces 13 101 13 [1,2,12,0,7,0,11,8,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step255760 : Forces 13 101 13 [1,2,0,12,7,0,11,8,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255761 : Forces 13 101 13 [1,2,0,0,7,12,11,8,0,6,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255762 : Forces 13 101 13 [1,2,0,0,7,0,11,8,12,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step168439 : Forces 13 101 12 [1,2,0,0,7,0,11,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step255758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255759⟩, step255760⟩, True.intro⟩, step255761⟩, True.intro⟩, True.intro⟩, step255762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168440 : Forces 13 101 12 [1,2,0,0,7,0,0,8,11,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step102279 : Forces 13 101 11 [1,2,0,0,7,0,0,8,0,6,4,5] [] Required := by
  refine splitGap ?_ step168435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168436⟩, step168437⟩, True.intro⟩, step168438⟩, step168439⟩, True.intro⟩, step168440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51379 : Forces 13 101 10 [1,2,0,0,7,0,0,8,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step102279
  decide +kernel

theorem step23017 : Forces 13 101 9 [1,2,0,0,7,0,0,8,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step51379
  decide +kernel

theorem step23018 : Forces 13 101 9 [1,2,0,0,7,0,0,0,8,6,4,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10672 : Forces 13 101 8 [1,2,0,0,7,0,0,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step23012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23013⟩, step23014⟩, True.intro⟩, step23015⟩, step23016⟩, step23017⟩, step23018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
