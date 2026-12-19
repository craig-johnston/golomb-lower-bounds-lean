import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22956 : Forces 13 101 9 [1,2,0,0,0,0,0,6,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step22957 : Forces 13 101 9 [1,2,8,0,0,0,0,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x3262922d482699e68a41852082902),(1,p 0xa52889a294a)] ?_
  decide +kernel

theorem step102110 : Forces 13 101 11 [1,2,0,8,0,0,0,6,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step102111 : Forces 13 101 11 [1,2,10,8,0,0,0,6,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step102112 : Forces 13 101 11 [1,2,0,8,10,0,0,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168117 : Forces 13 101 12 [1,2,0,8,0,10,0,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168118 : Forces 13 101 12 [1,2,11,8,0,10,0,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168119 : Forces 13 101 12 [1,2,0,8,11,10,0,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255382 : Forces 13 101 13 [1,2,0,8,0,10,11,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255383 : Forces 13 101 13 [1,2,12,8,0,10,11,6,7,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step404401 : Forces 13 101 15 [1,2,0,8,12,10,11,6,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404402 : Forces 13 101 15 [1,2,14,8,12,10,11,6,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404403 : Forces 13 101 15 [1,2,0,8,12,10,11,6,7,14,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350002 : Forces 13 101 14 [1,2,0,8,12,10,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step404401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255384 : Forces 13 101 13 [1,2,0,8,12,10,11,6,7,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350002
  decide +kernel

theorem step255385 : Forces 13 101 13 [1,2,0,8,0,10,11,6,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168120 : Forces 13 101 12 [1,2,0,8,0,10,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255383⟩, True.intro⟩, step255384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168121 : Forces 13 101 12 [1,2,0,8,0,10,0,6,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102113 : Forces 13 101 11 [1,2,0,8,0,10,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168118⟩, True.intro⟩, step168119⟩, True.intro⟩, step168120⟩, True.intro⟩, True.intro⟩, step168121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168122 : Forces 13 101 12 [1,2,0,8,0,0,10,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168123 : Forces 13 101 12 [1,2,11,8,0,0,10,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168124 : Forces 13 101 12 [1,2,0,8,11,0,10,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step255386 : Forces 13 101 13 [1,2,0,8,0,11,10,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255387 : Forces 13 101 13 [1,2,12,8,0,11,10,6,7,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255388 : Forces 13 101 13 [1,2,0,8,12,11,10,6,7,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255389 : Forces 13 101 13 [1,2,0,8,0,11,10,6,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168125 : Forces 13 101 12 [1,2,0,8,0,11,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255387⟩, True.intro⟩, step255388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168126 : Forces 13 101 12 [1,2,0,8,0,0,10,6,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102114 : Forces 13 101 11 [1,2,0,8,0,0,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168123⟩, True.intro⟩, step168124⟩, step168125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102115 : Forces 13 101 11 [1,2,0,8,0,0,0,6,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step51350 : Forces 13 101 10 [1,2,0,8,0,0,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step102110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102111⟩, True.intro⟩, step102112⟩, step102113⟩, step102114⟩, True.intro⟩, True.intro⟩, step102115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22958 : Forces 13 101 9 [1,2,0,8,0,0,0,6,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51350
  decide +kernel

theorem step102116 : Forces 13 101 11 [1,2,0,0,8,0,0,6,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step102117 : Forces 13 101 11 [1,2,10,0,8,0,0,6,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step102118 : Forces 13 101 11 [1,2,0,10,8,0,0,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168127 : Forces 13 101 12 [1,2,0,0,8,10,0,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168128 : Forces 13 101 12 [1,2,11,0,8,10,0,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168129 : Forces 13 101 12 [1,2,0,11,8,10,0,6,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255390 : Forces 13 101 13 [1,2,0,0,8,10,11,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255391 : Forces 13 101 13 [1,2,12,0,8,10,11,6,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255392 : Forces 13 101 13 [1,2,0,12,8,10,11,6,7,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255393 : Forces 13 101 13 [1,2,0,0,8,10,11,6,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168130 : Forces 13 101 12 [1,2,0,0,8,10,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255391⟩, step255392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168131 : Forces 13 101 12 [1,2,0,0,8,10,0,6,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step102119 : Forces 13 101 11 [1,2,0,0,8,10,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168128⟩, step168129⟩, True.intro⟩, True.intro⟩, step168130⟩, True.intro⟩, True.intro⟩, step168131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102120 : Forces 13 101 11 [1,2,0,0,8,0,10,6,7,0,4,5] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step102121 : Forces 13 101 11 [1,2,0,0,8,0,0,6,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step51351 : Forces 13 101 10 [1,2,0,0,8,0,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step102116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102117⟩, step102118⟩, True.intro⟩, step102119⟩, step102120⟩, True.intro⟩, True.intro⟩, step102121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22959 : Forces 13 101 9 [1,2,0,0,8,0,0,6,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51351
  decide +kernel

theorem step102122 : Forces 13 101 11 [1,2,0,0,0,8,0,6,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102123 : Forces 13 101 11 [1,2,10,0,0,8,0,6,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step168132 : Forces 13 101 12 [1,2,0,10,0,8,0,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168133 : Forces 13 101 12 [1,2,11,10,0,8,0,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255394 : Forces 13 101 13 [1,2,0,10,11,8,0,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255395 : Forces 13 101 13 [1,2,12,10,11,8,0,6,7,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step404404 : Forces 13 101 15 [1,2,0,10,11,8,12,6,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404405 : Forces 13 101 15 [1,2,14,10,11,8,12,6,7,0,4,5] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step404406 : Forces 13 101 15 [1,2,0,10,11,8,12,6,7,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step350003 : Forces 13 101 14 [1,2,0,10,11,8,12,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step404404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255396 : Forces 13 101 13 [1,2,0,10,11,8,12,6,7,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350003
  decide +kernel

theorem step255397 : Forces 13 101 13 [1,2,0,10,11,8,0,6,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168134 : Forces 13 101 12 [1,2,0,10,11,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255396⟩, True.intro⟩, True.intro⟩, step255397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255398 : Forces 13 101 13 [1,2,0,10,0,8,11,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255399 : Forces 13 101 13 [1,2,12,10,0,8,11,6,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404407 : Forces 13 101 15 [1,2,0,10,12,8,11,6,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404408 : Forces 13 101 15 [1,2,14,10,12,8,11,6,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step404409 : Forces 13 101 15 [1,2,0,10,12,8,11,6,7,14,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step350004 : Forces 13 101 14 [1,2,0,10,12,8,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step404407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255400 : Forces 13 101 13 [1,2,0,10,12,8,11,6,7,0,4,5] [] Required := by
  refine advance 7 9 ?_ step350004
  decide +kernel

theorem step255401 : Forces 13 101 13 [1,2,0,10,0,8,11,6,7,12,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step168135 : Forces 13 101 12 [1,2,0,10,0,8,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255399⟩, True.intro⟩, step255400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168136 : Forces 13 101 12 [1,2,0,10,0,8,0,6,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102124 : Forces 13 101 11 [1,2,0,10,0,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168133⟩, True.intro⟩, step168134⟩, True.intro⟩, step168135⟩, True.intro⟩, True.intro⟩, step168136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168137 : Forces 13 101 12 [1,2,0,0,10,8,0,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168138 : Forces 13 101 12 [1,2,11,0,10,8,0,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255402 : Forces 13 101 13 [1,2,0,11,10,8,0,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255403 : Forces 13 101 13 [1,2,12,11,10,8,0,6,7,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step255404 : Forces 13 101 13 [1,2,0,11,10,8,12,6,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255405 : Forces 13 101 13 [1,2,0,11,10,8,0,6,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168139 : Forces 13 101 12 [1,2,0,11,10,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255404⟩, True.intro⟩, True.intro⟩, step255405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255406 : Forces 13 101 13 [1,2,0,0,10,8,11,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255407 : Forces 13 101 13 [1,2,12,0,10,8,11,6,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255408 : Forces 13 101 13 [1,2,0,12,10,8,11,6,7,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255409 : Forces 13 101 13 [1,2,0,0,10,8,11,6,7,12,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step168140 : Forces 13 101 12 [1,2,0,0,10,8,11,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255407⟩, step255408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168141 : Forces 13 101 12 [1,2,0,0,10,8,0,6,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step102125 : Forces 13 101 11 [1,2,0,0,10,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168138⟩, step168139⟩, True.intro⟩, True.intro⟩, step168140⟩, True.intro⟩, True.intro⟩, step168141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168142 : Forces 13 101 12 [1,2,0,0,0,8,10,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168143 : Forces 13 101 12 [1,2,11,0,0,8,10,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255410 : Forces 13 101 13 [1,2,0,11,0,8,10,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255411 : Forces 13 101 13 [1,2,12,11,0,8,10,6,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255412 : Forces 13 101 13 [1,2,0,11,12,8,10,6,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255413 : Forces 13 101 13 [1,2,0,11,0,8,10,6,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step168144 : Forces 13 101 12 [1,2,0,11,0,8,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255411⟩, True.intro⟩, step255412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255414 : Forces 13 101 13 [1,2,0,0,11,8,10,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255415 : Forces 13 101 13 [1,2,12,0,11,8,10,6,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255416 : Forces 13 101 13 [1,2,0,12,11,8,10,6,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255417 : Forces 13 101 13 [1,2,0,0,11,8,10,6,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step168145 : Forces 13 101 12 [1,2,0,0,11,8,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255415⟩, step255416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168146 : Forces 13 101 12 [1,2,0,0,0,8,10,6,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step102126 : Forces 13 101 11 [1,2,0,0,0,8,10,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168143⟩, step168144⟩, step168145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102127 : Forces 13 101 11 [1,2,0,0,0,8,0,6,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51352 : Forces 13 101 10 [1,2,0,0,0,8,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step102122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102123⟩, step102124⟩, step102125⟩, True.intro⟩, step102126⟩, True.intro⟩, True.intro⟩, step102127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22960 : Forces 13 101 9 [1,2,0,0,0,8,0,6,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51352
  decide +kernel

theorem step102128 : Forces 13 101 11 [1,2,0,0,0,0,8,6,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step102129 : Forces 13 101 11 [1,2,10,0,0,0,8,6,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step168147 : Forces 13 101 12 [1,2,0,10,0,0,8,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168148 : Forces 13 101 12 [1,2,11,10,0,0,8,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step168149 : Forces 13 101 12 [1,2,0,10,11,0,8,6,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step255418 : Forces 13 101 13 [1,2,0,10,0,11,8,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255419 : Forces 13 101 13 [1,2,12,10,0,11,8,6,7,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255420 : Forces 13 101 13 [1,2,0,10,12,11,8,6,7,0,4,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step255421 : Forces 13 101 13 [1,2,0,10,0,11,8,6,7,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168150 : Forces 13 101 12 [1,2,0,10,0,11,8,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255419⟩, True.intro⟩, step255420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168151 : Forces 13 101 12 [1,2,0,10,0,0,8,6,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102130 : Forces 13 101 11 [1,2,0,10,0,0,8,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168148⟩, True.intro⟩, step168149⟩, step168150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102131 : Forces 13 101 11 [1,2,0,0,10,0,8,6,7,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step168152 : Forces 13 101 12 [1,2,0,0,0,10,8,6,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168153 : Forces 13 101 12 [1,2,11,0,0,10,8,6,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step255422 : Forces 13 101 13 [1,2,0,11,0,10,8,6,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255423 : Forces 13 101 13 [1,2,12,11,0,10,8,6,7,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255424 : Forces 13 101 13 [1,2,0,11,12,10,8,6,7,0,4,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step255425 : Forces 13 101 13 [1,2,0,11,0,10,8,6,7,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168154 : Forces 13 101 12 [1,2,0,11,0,10,8,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step255422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255423⟩, True.intro⟩, step255424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168155 : Forces 13 101 12 [1,2,0,0,11,10,8,6,7,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step168156 : Forces 13 101 12 [1,2,0,0,0,10,8,6,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step102132 : Forces 13 101 11 [1,2,0,0,0,10,8,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step168152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168153⟩, step168154⟩, step168155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102133 : Forces 13 101 11 [1,2,0,0,0,0,8,6,7,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51353 : Forces 13 101 10 [1,2,0,0,0,0,8,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step102128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102129⟩, step102130⟩, step102131⟩, step102132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22961 : Forces 13 101 9 [1,2,0,0,0,0,8,6,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51353
  decide +kernel

theorem step22962 : Forces 13 101 9 [1,2,0,0,0,0,0,6,7,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10659 : Forces 13 101 8 [1,2,0,0,0,0,0,6,7,0,4,5] [] Required := by
  refine splitGap ?_ step22956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22957⟩, step22958⟩, step22959⟩, step22960⟩, step22961⟩, True.intro⟩, True.intro⟩, step22962⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
