import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5616 : Forces 13 101 7 [1,0,0,0,4,0,2,0,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step27452 : Forces 13 101 9 [1,6,0,0,4,0,2,0,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27453 : Forces 13 101 9 [1,6,8,0,4,0,2,0,0,5,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831458a41852082902),(1,p 0x64c5a8aa2420e3c73142908)] ?_
  decide +kernel

theorem step27454 : Forces 13 101 9 [1,6,0,8,4,0,2,0,0,5,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27455 : Forces 13 101 9 [1,6,0,0,4,8,2,0,0,5,0,3] [] Required := by
  refine priced 9999 [(265,p 0x64c5a8cb2620e31061482913c718838c2),(158,p 0x64c5a8cb2620e29061282913c718838c2),(1217,p 0x19316a2a890838b1c318818c2),(371,p 0xb5ac2108)] ?_
  decide +kernel

theorem step59225 : Forces 13 101 10 [1,6,0,0,4,0,2,8,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step59226 : Forces 13 101 10 [1,6,9,0,4,0,2,8,0,5,0,3] [] Required := by
  refine priced 40 [(3,p 0x3262d464a4a0524e44831478a41852082902),(1,p 0x3262d464a4a0524e44831458a41842082102),(2,p 0x3262d45494a04a4e4473142908),(8,p 0x5ad6)] ?_
  decide +kernel

theorem step59227 : Forces 13 101 10 [1,6,0,9,4,0,2,8,0,5,0,3] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0624e54931441882c518828c2),(833,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59228 : Forces 13 101 10 [1,6,0,0,4,9,2,8,0,5,0,3] [] Required := by
  refine priced 9999 [(1176,p 0x19316a2e5250292712930f2c418820c2),(589,p 0x192d6a1294891c318818c2)] ?_
  decide +kernel

theorem step59229 : Forces 13 101 10 [1,6,0,0,4,0,2,8,9,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step179125 : Forces 13 101 12 [1,6,0,0,4,0,2,8,0,5,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step179126 : Forces 13 101 12 [1,6,11,0,4,0,2,8,0,5,9,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step179127 : Forces 13 101 12 [1,6,0,11,4,0,2,8,0,5,9,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step179128 : Forces 13 101 12 [1,6,0,0,4,11,2,8,0,5,9,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step179129 : Forces 13 101 12 [1,6,0,0,4,0,2,8,11,5,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111644 : Forces 13 101 11 [1,6,0,0,4,0,2,8,0,5,9,3] [] Required := by
  refine splitGap ?_ step179125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179126⟩, step179127⟩, True.intro⟩, step179128⟩, True.intro⟩, True.intro⟩, step179129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59230 : Forces 13 101 10 [1,6,0,0,4,0,2,8,0,5,9,3] [] Required := by
  refine advance 6 8 ?_ step111644
  decide +kernel

theorem step27456 : Forces 13 101 9 [1,6,0,0,4,0,2,8,0,5,0,3] [] Required := by
  refine splitGap ?_ step59225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59226⟩, step59227⟩, True.intro⟩, step59228⟩, True.intro⟩, True.intro⟩, step59229⟩, True.intro⟩, step59230⟩, True.intro⟩
  decide +kernel

theorem step27457 : Forces 13 101 9 [1,6,0,0,4,0,2,0,8,5,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59231 : Forces 13 101 10 [1,6,0,0,4,0,2,0,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59232 : Forces 13 101 10 [1,6,9,0,4,0,2,0,0,5,8,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step59233 : Forces 13 101 10 [1,6,0,9,4,0,2,0,0,5,8,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step59234 : Forces 13 101 10 [1,6,0,0,4,9,2,0,0,5,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59235 : Forces 13 101 10 [1,6,0,0,4,0,2,9,0,5,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59236 : Forces 13 101 10 [1,6,0,0,4,0,2,0,9,5,8,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27458 : Forces 13 101 9 [1,6,0,0,4,0,2,0,0,5,8,3] [] Required := by
  refine splitGap ?_ step59231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59232⟩, step59233⟩, True.intro⟩, step59234⟩, True.intro⟩, step59235⟩, step59236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12532 : Forces 13 101 8 [1,6,0,0,4,0,2,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step27452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27453⟩, step27454⟩, True.intro⟩, step27455⟩, True.intro⟩, step27456⟩, step27457⟩, True.intro⟩, step27458⟩, True.intro⟩
  decide +kernel

theorem step5617 : Forces 13 101 7 [1,6,0,0,4,0,2,0,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step12532
  decide +kernel

theorem step5618 : Forces 13 101 7 [1,0,6,0,4,0,2,0,0,5,0,3] [] Required := by
  refine priced 10002 [(222,p 0xc98b51964c41c990628f1c83162882),(334,p 0xc98b51954a41c890628b1483162882),(333,p 0xc98b51954a41c890628b1483122082),(889,p 0xc98b51544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step5619 : Forces 13 101 7 [1,0,0,6,4,0,2,0,0,5,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b51964c41c99062883107962882),(770,p 0xc98b51954a41c89062873105962882),(128,p 0xc98b51944841c78e628731048a1082),(769,p 0x316b0a1082)] ?_
  decide +kernel

theorem step5620 : Forces 13 101 7 [1,0,0,0,4,6,2,0,0,5,0,3] [] Required := by
  refine priced 10002 [(312,p 0xc98b51964c41c620c2d052279e3882),(33,p 0xc98b5194c941c420c21052279e3882),(312,p 0x64c5a8ca64a0e21061a4922082),(33,p 0x64c5a8ca6420e21061a4922082),(919,p 0x3262d455121071238e1882)] ?_
  decide +kernel

theorem step5621 : Forces 13 101 7 [1,0,0,0,4,0,2,6,0,5,0,3] [] Required := by
  refine priced 10003 [(317,p 0xc98b519312818939524c5226962882),(370,p 0xc98b519312814939120c5226962882),(70,p 0xc98b519312814939120c51a5962882),(282,p 0x64c5a8a92941120c51658e1882),(1091,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5622 : Forces 13 101 7 [1,0,0,0,4,0,2,0,6,5,0,3] [] Required := by
  refine priced 10002 [(381,p 0xc98b50c5a4c98839528c51e7962882),(238,p 0xc98b50c5a4a94838f1cc51e5962882),(79,p 0xc98b50c5a4a94838f1cc51658e1882),(635,p 0xc98b50c5a4990838f1cc51658e1882),(96,p 0x3262d42d6910840f1cc51638a1082)] ?_
  decide +kernel

theorem step12533 : Forces 13 101 8 [1,0,0,0,4,0,2,0,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step111645 : Forces 13 101 11 [1,7,0,0,4,0,2,0,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111646 : Forces 13 101 11 [1,7,10,0,4,0,2,0,0,5,6,3] [] Required := by
  refine priced 2 [(1,p 0x2a89083873182908)] ?_
  decide +kernel

theorem step111647 : Forces 13 101 11 [1,7,0,10,4,0,2,0,0,5,6,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step111648 : Forces 13 101 11 [1,7,0,0,4,10,2,0,0,5,6,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step111649 : Forces 13 101 11 [1,7,0,0,4,0,2,10,0,5,6,3] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c890628f2c518828c2),(2,p 0xa4a478e628b1c318818c2),(1,p 0x1618c6)] ?_
  decide +kernel

theorem step111650 : Forces 13 101 11 [1,7,0,0,4,0,2,0,10,5,6,3] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59237 : Forces 13 101 10 [1,7,0,0,4,0,2,0,0,5,6,3] [] Required := by
  refine splitGap ?_ step111645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111646⟩, step111647⟩, True.intro⟩, step111648⟩, True.intro⟩, step111649⟩, step111650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27459 : Forces 13 101 9 [1,7,0,0,4,0,2,0,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step59237
  decide +kernel

theorem step12534 : Forces 13 101 8 [1,7,0,0,4,0,2,0,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step27459
  decide +kernel

theorem step12535 : Forces 13 101 8 [1,0,7,0,4,0,2,0,0,5,6,3] [] Required := by
  refine priced 10000 [(714,p 0x1964b41c890628f1483162882),(715,p 0x1544841c78e628b10830e1882),(357,p 0x55121071e398a14840e1882)] ?_
  decide +kernel

theorem step12536 : Forces 13 101 8 [1,0,0,7,4,0,2,0,0,5,6,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step12537 : Forces 13 101 8 [1,0,0,0,4,7,2,0,0,5,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12538 : Forces 13 101 8 [1,0,0,0,4,0,2,7,0,5,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12539 : Forces 13 101 8 [1,0,0,0,4,0,2,0,7,5,6,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5623 : Forces 13 101 7 [1,0,0,0,4,0,2,0,0,5,6,3] [] Required := by
  refine splitGap ?_ step12533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12534⟩, step12535⟩, step12536⟩, True.intro⟩, step12537⟩, True.intro⟩, step12538⟩, step12539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2133 : Forces 13 101 6 [1,0,0,0,4,0,2,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step5616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5617⟩, step5618⟩, step5619⟩, True.intro⟩, step5620⟩, True.intro⟩, step5621⟩, step5622⟩, True.intro⟩, step5623⟩, True.intro⟩
  decide +kernel

theorem step5624 : Forces 13 101 7 [1,0,0,0,4,0,2,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step59238 : Forces 13 101 10 [1,6,0,0,4,0,2,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111651 : Forces 13 101 11 [1,6,9,0,4,0,2,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111652 : Forces 13 101 11 [1,6,9,10,4,0,2,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step111653 : Forces 13 101 11 [1,6,9,0,4,10,2,0,0,0,5,3] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step179130 : Forces 13 101 12 [1,6,9,0,4,0,2,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step179131 : Forces 13 101 12 [1,6,9,11,4,0,2,10,0,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step179132 : Forces 13 101 12 [1,6,9,0,4,11,2,10,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step356709 : Forces 13 101 14 [1,6,9,0,4,0,2,10,11,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407752 : Forces 13 101 15 [1,6,9,13,4,0,2,10,11,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407753 : Forces 13 101 15 [1,6,9,13,4,14,2,10,11,0,5,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step407754 : Forces 13 101 15 [1,6,9,13,4,0,2,10,11,14,5,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step356710 : Forces 13 101 14 [1,6,9,13,4,0,2,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step407752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356711 : Forces 13 101 14 [1,6,9,0,4,13,2,10,11,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step356712 : Forces 13 101 14 [1,6,9,0,4,0,2,10,11,13,5,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step267038 : Forces 13 101 13 [1,6,9,0,4,0,2,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step356709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356710⟩, True.intro⟩, step356711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179133 : Forces 13 101 12 [1,6,9,0,4,0,2,10,11,0,5,3] [] Required := by
  refine advance 6 8 ?_ step267038
  decide +kernel

theorem step179134 : Forces 13 101 12 [1,6,9,0,4,0,2,10,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111654 : Forces 13 101 11 [1,6,9,0,4,0,2,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step179130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179131⟩, True.intro⟩, step179132⟩, True.intro⟩, True.intro⟩, step179133⟩, step179134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179135 : Forces 13 101 12 [1,6,9,0,4,0,2,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179136 : Forces 13 101 12 [1,6,9,11,4,0,2,0,10,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step179137 : Forces 13 101 12 [1,6,9,0,4,11,2,0,10,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step267039 : Forces 13 101 13 [1,6,9,0,4,0,2,11,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267040 : Forces 13 101 13 [1,6,9,12,4,0,2,11,10,0,5,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step267041 : Forces 13 101 13 [1,6,9,0,4,12,2,11,10,0,5,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step267042 : Forces 13 101 13 [1,6,9,0,4,0,2,11,10,12,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step179138 : Forces 13 101 12 [1,6,9,0,4,0,2,11,10,0,5,3] [] Required := by
  refine splitGap ?_ step267039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267040⟩, True.intro⟩, step267041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179139 : Forces 13 101 12 [1,6,9,0,4,0,2,0,10,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111655 : Forces 13 101 11 [1,6,9,0,4,0,2,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step179135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179136⟩, True.intro⟩, step179137⟩, True.intro⟩, step179138⟩, True.intro⟩, step179139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111656 : Forces 13 101 11 [1,6,9,0,4,0,2,0,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step59239 : Forces 13 101 10 [1,6,9,0,4,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step111651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111652⟩, True.intro⟩, step111653⟩, True.intro⟩, step111654⟩, step111655⟩, step111656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111657 : Forces 13 101 11 [1,6,0,9,4,0,2,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111658 : Forces 13 101 11 [1,6,10,9,4,0,2,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step111659 : Forces 13 101 11 [1,6,0,9,4,10,2,0,0,0,5,3] [] Required := by
  refine priced 10004 [(154,p 0x1965931071483094144a083c718838c2),(308,p 0xcb29928388418420a2c418820c2),(615,p 0x6594c941c420c24418820c2),(308,p 0x6574c941c420c24418820c2),(461,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step179140 : Forces 13 101 12 [1,6,0,9,4,0,2,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179141 : Forces 13 101 12 [1,6,11,9,4,0,2,10,0,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step179142 : Forces 13 101 12 [1,6,0,9,4,11,2,10,0,0,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step179143 : Forces 13 101 12 [1,6,0,9,4,0,2,10,11,0,5,3] [] Required := by
  refine priced 99 [(2,p 0xc98a48c520628e4c831441882c518828c2),(3,p 0xc98a48b520528e4c831441882c518828c2),(1,p 0xc98a48a520528e4c831441882c518828c2),(2,p 0xc98a48a520528e4c831439882c518828c2),(3,p 0xc98a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step407755 : Forces 13 101 15 [1,6,0,9,4,0,2,10,0,11,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407756 : Forces 13 101 15 [1,6,14,9,4,0,2,10,0,11,5,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4483143988)] ?_
  decide +kernel

theorem step407757 : Forces 13 101 15 [1,6,0,9,4,14,2,10,0,11,5,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407758 : Forces 13 101 15 [1,6,0,9,4,0,2,10,14,11,5,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step356713 : Forces 13 101 14 [1,6,0,9,4,0,2,10,0,11,5,3] [] Required := by
  refine splitGap ?_ step407755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407756⟩, True.intro⟩, True.intro⟩, step407757⟩, True.intro⟩, True.intro⟩, step407758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267043 : Forces 13 101 13 [1,6,0,9,4,0,2,10,0,11,5,3] [] Required := by
  refine advance 3 5 ?_ step356713
  decide +kernel

theorem step179144 : Forces 13 101 12 [1,6,0,9,4,0,2,10,0,11,5,3] [] Required := by
  refine advance 6 8 ?_ step267043
  decide +kernel

theorem step111660 : Forces 13 101 11 [1,6,0,9,4,0,2,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step179140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179141⟩, True.intro⟩, True.intro⟩, step179142⟩, True.intro⟩, True.intro⟩, step179143⟩, step179144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179145 : Forces 13 101 12 [1,6,0,9,4,0,2,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179146 : Forces 13 101 12 [1,6,11,9,4,0,2,0,10,0,5,3] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step179147 : Forces 13 101 12 [1,6,0,9,4,11,2,0,10,0,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step179148 : Forces 13 101 12 [1,6,0,9,4,0,2,11,10,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step267044 : Forces 13 101 13 [1,6,0,9,4,0,2,0,10,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267045 : Forces 13 101 13 [1,6,12,9,4,0,2,0,10,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step267046 : Forces 13 101 13 [1,6,0,9,4,12,2,0,10,11,5,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step267047 : Forces 13 101 13 [1,6,0,9,4,0,2,12,10,11,5,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step179149 : Forces 13 101 12 [1,6,0,9,4,0,2,0,10,11,5,3] [] Required := by
  refine splitGap ?_ step267044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267045⟩, True.intro⟩, True.intro⟩, step267046⟩, True.intro⟩, step267047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111661 : Forces 13 101 11 [1,6,0,9,4,0,2,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step179145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179146⟩, True.intro⟩, True.intro⟩, step179147⟩, True.intro⟩, step179148⟩, True.intro⟩, step179149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179150 : Forces 13 101 12 [1,6,0,9,4,0,2,0,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179151 : Forces 13 101 12 [1,6,11,9,4,0,2,0,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step179152 : Forces 13 101 12 [1,6,0,9,4,11,2,0,0,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step179153 : Forces 13 101 12 [1,6,0,9,4,0,2,11,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step267048 : Forces 13 101 13 [1,6,0,9,4,0,2,0,11,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267049 : Forces 13 101 13 [1,6,12,9,4,0,2,0,11,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step267050 : Forces 13 101 13 [1,6,0,9,4,12,2,0,11,10,5,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step267051 : Forces 13 101 13 [1,6,0,9,4,0,2,12,11,10,5,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step179154 : Forces 13 101 12 [1,6,0,9,4,0,2,0,11,10,5,3] [] Required := by
  refine splitGap ?_ step267048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267049⟩, True.intro⟩, True.intro⟩, step267050⟩, True.intro⟩, step267051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111662 : Forces 13 101 11 [1,6,0,9,4,0,2,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step179150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179151⟩, True.intro⟩, True.intro⟩, step179152⟩, True.intro⟩, step179153⟩, step179154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59240 : Forces 13 101 10 [1,6,0,9,4,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step111657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111658⟩, True.intro⟩, True.intro⟩, step111659⟩, True.intro⟩, step111660⟩, step111661⟩, step111662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59241 : Forces 13 101 10 [1,6,0,0,4,9,2,0,0,0,5,3] [] Required := by
  refine priced 9999 [(357,p 0x32cb2620e29061282913c718838c2),(357,p 0x32ca64a0e210610828f24318818c2),(1072,p 0xca6890838b1c318818c2)] ?_
  decide +kernel

theorem step111663 : Forces 13 101 11 [1,6,0,0,4,0,2,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267052 : Forces 13 101 13 [1,6,10,0,4,0,2,9,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step267053 : Forces 13 101 13 [1,6,10,12,4,0,2,9,0,0,5,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step267054 : Forces 13 101 13 [1,6,10,0,4,12,2,9,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step356714 : Forces 13 101 14 [1,6,10,0,4,0,2,9,12,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356715 : Forces 13 101 14 [1,6,10,13,4,0,2,9,12,0,5,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step356716 : Forces 13 101 14 [1,6,10,0,4,13,2,9,12,0,5,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step356717 : Forces 13 101 14 [1,6,10,0,4,0,2,9,12,13,5,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step267055 : Forces 13 101 13 [1,6,10,0,4,0,2,9,12,0,5,3] [] Required := by
  refine splitGap ?_ step356714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356715⟩, True.intro⟩, step356716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267056 : Forces 13 101 13 [1,6,10,0,4,0,2,9,0,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step179155 : Forces 13 101 12 [1,6,10,0,4,0,2,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step267052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267053⟩, True.intro⟩, step267054⟩, True.intro⟩, True.intro⟩, step267055⟩, step267056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111664 : Forces 13 101 11 [1,6,10,0,4,0,2,9,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step179155
  decide +kernel

theorem step267057 : Forces 13 101 13 [1,6,0,10,4,0,2,9,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267058 : Forces 13 101 13 [1,6,12,10,4,0,2,9,0,0,5,3] [] Required := by
  refine priced 5000 [(156,p 0x1964c4a05a4e4483143988),(469,p 0x1964a4a04a4e4483143988)] ?_
  decide +kernel

theorem step267059 : Forces 13 101 13 [1,6,0,10,4,12,2,9,0,0,5,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step267060 : Forces 13 101 13 [1,6,0,10,4,0,2,9,12,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c8314418834518828c2),(527,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step356718 : Forces 13 101 14 [1,6,0,10,4,0,2,9,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356719 : Forces 13 101 14 [1,6,13,10,4,0,2,9,0,12,5,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step356720 : Forces 13 101 14 [1,6,0,10,4,13,2,9,0,12,5,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step356721 : Forces 13 101 14 [1,6,0,10,4,0,2,9,13,12,5,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step267061 : Forces 13 101 13 [1,6,0,10,4,0,2,9,0,12,5,3] [] Required := by
  refine splitGap ?_ step356718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356719⟩, True.intro⟩, True.intro⟩, step356720⟩, True.intro⟩, True.intro⟩, step356721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179156 : Forces 13 101 12 [1,6,0,10,4,0,2,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step267057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267058⟩, True.intro⟩, True.intro⟩, step267059⟩, True.intro⟩, True.intro⟩, step267060⟩, step267061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111665 : Forces 13 101 11 [1,6,0,10,4,0,2,9,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step179156
  decide +kernel

theorem step111666 : Forces 13 101 11 [1,6,0,0,4,10,2,9,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step111667 : Forces 13 101 11 [1,6,0,0,4,0,2,9,10,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step267062 : Forces 13 101 13 [1,6,0,0,4,0,2,9,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267063 : Forces 13 101 13 [1,6,12,0,4,0,2,9,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356722 : Forces 13 101 14 [1,6,0,12,4,0,2,9,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407759 : Forces 13 101 15 [1,6,13,12,4,0,2,9,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407760 : Forces 13 101 15 [1,6,13,12,4,14,2,9,0,10,5,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step407761 : Forces 13 101 15 [1,6,13,12,4,0,2,9,14,10,5,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step356723 : Forces 13 101 14 [1,6,13,12,4,0,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step407759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407760⟩, True.intro⟩, True.intro⟩, step407761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356724 : Forces 13 101 14 [1,6,0,12,4,13,2,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356725 : Forces 13 101 14 [1,6,0,12,4,0,2,9,13,10,5,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step267064 : Forces 13 101 13 [1,6,0,12,4,0,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step356722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356723⟩, True.intro⟩, True.intro⟩, step356724⟩, True.intro⟩, True.intro⟩, step356725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267065 : Forces 13 101 13 [1,6,0,0,4,12,2,9,0,10,5,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step267066 : Forces 13 101 13 [1,6,0,0,4,0,2,9,12,10,5,3] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step179157 : Forces 13 101 12 [1,6,0,0,4,0,2,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step267062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267063⟩, step267064⟩, True.intro⟩, step267065⟩, True.intro⟩, True.intro⟩, step267066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111668 : Forces 13 101 11 [1,6,0,0,4,0,2,9,0,10,5,3] [] Required := by
  refine advance 6 8 ?_ step179157
  decide +kernel

theorem step59242 : Forces 13 101 10 [1,6,0,0,4,0,2,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step111663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111664⟩, step111665⟩, True.intro⟩, step111666⟩, True.intro⟩, True.intro⟩, step111667⟩, step111668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111669 : Forces 13 101 11 [1,6,0,0,4,0,2,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179158 : Forces 13 101 12 [1,6,10,0,4,0,2,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179159 : Forces 13 101 12 [1,6,10,11,4,0,2,0,9,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step179160 : Forces 13 101 12 [1,6,10,0,4,11,2,0,9,0,5,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step267067 : Forces 13 101 13 [1,6,10,0,4,0,2,11,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267068 : Forces 13 101 13 [1,6,10,12,4,0,2,11,9,0,5,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step267069 : Forces 13 101 13 [1,6,10,0,4,12,2,11,9,0,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step267070 : Forces 13 101 13 [1,6,10,0,4,0,2,11,9,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step179161 : Forces 13 101 12 [1,6,10,0,4,0,2,11,9,0,5,3] [] Required := by
  refine splitGap ?_ step267067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267068⟩, True.intro⟩, step267069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179162 : Forces 13 101 12 [1,6,10,0,4,0,2,0,9,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step111670 : Forces 13 101 11 [1,6,10,0,4,0,2,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step179158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179159⟩, True.intro⟩, step179160⟩, True.intro⟩, step179161⟩, True.intro⟩, step179162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179163 : Forces 13 101 12 [1,6,0,10,4,0,2,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179164 : Forces 13 101 12 [1,6,11,10,4,0,2,0,9,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step179165 : Forces 13 101 12 [1,6,0,10,4,11,2,0,9,0,5,3] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x64c5249928388418420a2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step179166 : Forces 13 101 12 [1,6,0,10,4,0,2,11,9,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step267071 : Forces 13 101 13 [1,6,0,10,4,0,2,0,9,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267072 : Forces 13 101 13 [1,6,12,10,4,0,2,0,9,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step267073 : Forces 13 101 13 [1,6,0,10,4,12,2,0,9,11,5,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step267074 : Forces 13 101 13 [1,6,0,10,4,0,2,12,9,11,5,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step179167 : Forces 13 101 12 [1,6,0,10,4,0,2,0,9,11,5,3] [] Required := by
  refine splitGap ?_ step267071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267072⟩, True.intro⟩, True.intro⟩, step267073⟩, True.intro⟩, step267074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111671 : Forces 13 101 11 [1,6,0,10,4,0,2,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step179163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179164⟩, True.intro⟩, True.intro⟩, step179165⟩, True.intro⟩, step179166⟩, True.intro⟩, step179167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179168 : Forces 13 101 12 [1,6,0,0,4,10,2,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step179169 : Forces 13 101 12 [1,6,11,0,4,10,2,0,9,0,5,3] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step179170 : Forces 13 101 12 [1,6,0,11,4,10,2,0,9,0,5,3] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x64c5249928388418420a2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step179171 : Forces 13 101 12 [1,6,0,0,4,10,2,11,9,0,5,3] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3912c518828c2),(769,p 0x14a5091c318818c2),(770,p 0x1218c6)] ?_
  decide +kernel

theorem step179172 : Forces 13 101 12 [1,6,0,0,4,10,2,0,9,11,5,3] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step111672 : Forces 13 101 11 [1,6,0,0,4,10,2,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step179168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179169⟩, step179170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179171⟩, True.intro⟩, step179172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111673 : Forces 13 101 11 [1,6,0,0,4,0,2,10,9,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step179173 : Forces 13 101 12 [1,6,0,0,4,0,2,0,9,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179174 : Forces 13 101 12 [1,6,11,0,4,0,2,0,9,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step179175 : Forces 13 101 12 [1,6,0,11,4,0,2,0,9,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step179176 : Forces 13 101 12 [1,6,0,0,4,11,2,0,9,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step179177 : Forces 13 101 12 [1,6,0,0,4,0,2,11,9,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111674 : Forces 13 101 11 [1,6,0,0,4,0,2,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step179173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179174⟩, step179175⟩, True.intro⟩, step179176⟩, True.intro⟩, step179177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59243 : Forces 13 101 10 [1,6,0,0,4,0,2,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step111669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111670⟩, step111671⟩, True.intro⟩, step111672⟩, True.intro⟩, step111673⟩, True.intro⟩, step111674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111675 : Forces 13 101 11 [1,6,0,0,4,0,2,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111676 : Forces 13 101 11 [1,6,10,0,4,0,2,0,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step111677 : Forces 13 101 11 [1,6,0,10,4,0,2,0,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step111678 : Forces 13 101 11 [1,6,0,0,4,10,2,0,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step179178 : Forces 13 101 12 [1,6,0,0,4,0,2,10,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step179179 : Forces 13 101 12 [1,6,11,0,4,0,2,10,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356726 : Forces 13 101 14 [1,6,0,11,4,0,2,10,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step445051 : Forces 13 101 17 [1,6,13,11,4,0,2,10,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445052 : Forces 13 101 17 [1,6,13,11,4,16,2,10,0,9,5,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step445053 : Forces 13 101 17 [1,6,13,11,4,0,2,10,16,9,5,3] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step433715 : Forces 13 101 16 [1,6,13,11,4,0,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step445051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445052⟩, True.intro⟩, True.intro⟩, step445053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407762 : Forces 13 101 15 [1,6,13,11,4,0,2,10,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step433715
  decide +kernel

theorem step356727 : Forces 13 101 14 [1,6,13,11,4,0,2,10,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step407762
  decide +kernel

theorem step356728 : Forces 13 101 14 [1,6,0,11,4,13,2,10,0,9,5,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step356729 : Forces 13 101 14 [1,6,0,11,4,0,2,10,13,9,5,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step267075 : Forces 13 101 13 [1,6,0,11,4,0,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step356726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356727⟩, True.intro⟩, True.intro⟩, step356728⟩, True.intro⟩, True.intro⟩, step356729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179180 : Forces 13 101 12 [1,6,0,11,4,0,2,10,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step267075
  decide +kernel

theorem step179181 : Forces 13 101 12 [1,6,0,0,4,11,2,10,0,9,5,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step179182 : Forces 13 101 12 [1,6,0,0,4,0,2,10,11,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111679 : Forces 13 101 11 [1,6,0,0,4,0,2,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step179178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179179⟩, step179180⟩, True.intro⟩, step179181⟩, True.intro⟩, True.intro⟩, step179182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179183 : Forces 13 101 12 [1,6,0,0,4,0,2,0,10,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179184 : Forces 13 101 12 [1,6,11,0,4,0,2,0,10,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267076 : Forces 13 101 13 [1,6,0,11,4,0,2,0,10,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267077 : Forces 13 101 13 [1,6,12,11,4,0,2,0,10,9,5,3] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step267078 : Forces 13 101 13 [1,6,0,11,4,12,2,0,10,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step267079 : Forces 13 101 13 [1,6,0,11,4,0,2,12,10,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step179185 : Forces 13 101 12 [1,6,0,11,4,0,2,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step267076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267077⟩, True.intro⟩, True.intro⟩, step267078⟩, True.intro⟩, step267079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179186 : Forces 13 101 12 [1,6,0,0,4,11,2,0,10,9,5,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step179187 : Forces 13 101 12 [1,6,0,0,4,0,2,11,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111680 : Forces 13 101 11 [1,6,0,0,4,0,2,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step179183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179184⟩, step179185⟩, True.intro⟩, step179186⟩, True.intro⟩, step179187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59244 : Forces 13 101 10 [1,6,0,0,4,0,2,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step111675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111676⟩, step111677⟩, True.intro⟩, step111678⟩, True.intro⟩, step111679⟩, step111680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27460 : Forces 13 101 9 [1,6,0,0,4,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step59238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59239⟩, step59240⟩, True.intro⟩, step59241⟩, True.intro⟩, step59242⟩, step59243⟩, step59244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12540 : Forces 13 101 8 [1,6,0,0,4,0,2,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27460
  decide +kernel

theorem step5625 : Forces 13 101 7 [1,6,0,0,4,0,2,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12540
  decide +kernel

end Pure13L101
