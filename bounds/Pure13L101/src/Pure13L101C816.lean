import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31995 : Forces 13 101 9 [1,3,0,0,5,7,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step31996 : Forces 13 101 9 [1,3,8,0,5,7,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step31997 : Forces 13 101 9 [1,3,0,8,5,7,6,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step31998 : Forces 13 101 9 [1,3,0,0,5,7,6,8,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step67997 : Forces 13 101 10 [1,3,0,0,5,7,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step67998 : Forces 13 101 10 [1,3,9,0,5,7,6,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67999 : Forces 13 101 10 [1,3,0,9,5,7,6,0,8,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step68000 : Forces 13 101 10 [1,3,0,0,5,7,6,9,8,0,0,2] [] Required := by
  refine priced 99 [(5,p 0x32c98a48c520628e314614a2933c718838c2),(1,p 0x659294914a40b1c318818c2),(7,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step124245 : Forces 13 101 11 [1,3,0,0,5,7,6,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124246 : Forces 13 101 11 [1,3,10,0,5,7,6,0,8,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step124247 : Forces 13 101 11 [1,3,0,10,5,7,6,0,8,9,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step124248 : Forces 13 101 11 [1,3,0,0,5,7,6,10,8,9,0,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step124249 : Forces 13 101 11 [1,3,0,0,5,7,6,0,8,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68001 : Forces 13 101 10 [1,3,0,0,5,7,6,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step124245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124246⟩, step124247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124248⟩, True.intro⟩, True.intro⟩, step124249⟩, True.intro⟩
  decide +kernel

theorem step124250 : Forces 13 101 11 [1,3,0,0,5,7,6,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step124251 : Forces 13 101 11 [1,3,10,0,5,7,6,0,8,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step124252 : Forces 13 101 11 [1,3,0,10,5,7,6,0,8,0,9,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a499290714830941442083c718838c2),(666,p 0xa5284210),(2000,p 0x5294)] ?_
  decide +kernel

theorem step124253 : Forces 13 101 11 [1,3,0,0,5,7,6,10,8,0,9,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step124254 : Forces 13 101 11 [1,3,0,0,5,7,6,0,8,10,9,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step68002 : Forces 13 101 10 [1,3,0,0,5,7,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step124250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124251⟩, step124252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124253⟩, True.intro⟩, step124254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31999 : Forces 13 101 9 [1,3,0,0,5,7,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67998⟩, step67999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68000⟩, True.intro⟩, step68001⟩, step68002⟩, True.intro⟩
  decide +kernel

theorem step68003 : Forces 13 101 10 [1,3,0,0,5,7,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68004 : Forces 13 101 10 [1,3,9,0,5,7,6,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step68005 : Forces 13 101 10 [1,3,0,9,5,7,6,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step68006 : Forces 13 101 10 [1,3,0,0,5,7,6,9,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step124255 : Forces 13 101 11 [1,3,0,0,5,7,6,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124256 : Forces 13 101 11 [1,3,10,0,5,7,6,0,9,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step124257 : Forces 13 101 11 [1,3,0,10,5,7,6,0,9,8,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step124258 : Forces 13 101 11 [1,3,0,0,5,7,6,10,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124259 : Forces 13 101 11 [1,3,0,0,5,7,6,0,9,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68007 : Forces 13 101 10 [1,3,0,0,5,7,6,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step124255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124256⟩, step124257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124258⟩, True.intro⟩, True.intro⟩, step124259⟩, True.intro⟩
  decide +kernel

theorem step68008 : Forces 13 101 10 [1,3,0,0,5,7,6,0,0,8,9,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32000 : Forces 13 101 9 [1,3,0,0,5,7,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step68003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68004⟩, step68005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68006⟩, step68007⟩, True.intro⟩, step68008⟩, True.intro⟩
  decide +kernel

theorem step68009 : Forces 13 101 10 [1,3,0,0,5,7,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step68010 : Forces 13 101 10 [1,3,9,0,5,7,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step68011 : Forces 13 101 10 [1,3,0,9,5,7,6,0,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xcb2a928388418420a34518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step68012 : Forces 13 101 10 [1,3,0,0,5,7,6,9,0,0,8,2] [] Required := by
  refine priced 4999 [(128,p 0x1964c4a0524e25261292933c718838c2),(641,p 0x655252812938d1c318818c2),(385,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198076 : Forces 13 101 12 [1,3,0,0,5,7,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198077 : Forces 13 101 12 [1,3,11,0,5,7,6,0,9,0,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x529444841c2908),(3334,p 0x14a5084202108)] ?_
  decide +kernel

theorem step413616 : Forces 13 101 15 [1,3,0,11,5,7,6,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step413617 : Forces 13 101 15 [1,3,14,11,5,7,6,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step413618 : Forces 13 101 15 [1,3,0,11,5,7,6,14,9,0,8,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step413619 : Forces 13 101 15 [1,3,0,11,5,7,6,0,9,14,8,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step367959 : Forces 13 101 14 [1,3,0,11,5,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step413616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413618⟩, True.intro⟩, step413619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287851 : Forces 13 101 13 [1,3,0,11,5,7,6,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step367959
  decide +kernel

theorem step198078 : Forces 13 101 12 [1,3,0,11,5,7,6,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step287851
  decide +kernel

theorem step413620 : Forces 13 101 15 [1,3,0,0,5,7,6,11,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413621 : Forces 13 101 15 [1,3,14,0,5,7,6,11,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step413622 : Forces 13 101 15 [1,3,0,14,5,7,6,11,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step413623 : Forces 13 101 15 [1,3,0,0,5,7,6,11,9,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step367960 : Forces 13 101 14 [1,3,0,0,5,7,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step413620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413621⟩, step413622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287852 : Forces 13 101 13 [1,3,0,0,5,7,6,11,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step367960
  decide +kernel

theorem step198079 : Forces 13 101 12 [1,3,0,0,5,7,6,11,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step287852
  decide +kernel

theorem step413624 : Forces 13 101 15 [1,3,0,0,5,7,6,0,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step413625 : Forces 13 101 15 [1,3,14,0,5,7,6,0,9,11,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step413626 : Forces 13 101 15 [1,3,0,14,5,7,6,0,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413627 : Forces 13 101 15 [1,3,0,0,5,7,6,14,9,11,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step367961 : Forces 13 101 14 [1,3,0,0,5,7,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step413624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413625⟩, step413626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287853 : Forces 13 101 13 [1,3,0,0,5,7,6,0,9,11,8,2] [] Required := by
  refine advance 5 7 ?_ step367961
  decide +kernel

theorem step198080 : Forces 13 101 12 [1,3,0,0,5,7,6,0,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step287853
  decide +kernel

theorem step124260 : Forces 13 101 11 [1,3,0,0,5,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step198076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198077⟩, step198078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198079⟩, True.intro⟩, step198080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68013 : Forces 13 101 10 [1,3,0,0,5,7,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124260
  decide +kernel

theorem step68014 : Forces 13 101 10 [1,3,0,0,5,7,6,0,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32001 : Forces 13 101 9 [1,3,0,0,5,7,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step68009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68010⟩, step68011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68012⟩, step68013⟩, step68014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14406 : Forces 13 101 8 [1,3,0,0,5,7,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31996⟩, step31997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31998⟩, step31999⟩, step32000⟩, step32001⟩, True.intro⟩
  decide +kernel

theorem step32002 : Forces 13 101 9 [1,3,0,0,5,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step68015 : Forces 13 101 10 [1,3,8,0,5,0,6,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step68016 : Forces 13 101 10 [1,3,8,9,5,0,6,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step68017 : Forces 13 101 10 [1,3,8,0,5,9,6,7,0,0,0,2] [] Required := by
  refine priced 9999 [(441,p 0x32cb26250312714930a49488e41872083902),(147,p 0xcb2a92940949c2908),(1030,p 0x6594c94a02908),(147,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step68018 : Forces 13 101 10 [1,3,8,0,5,0,6,7,9,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0xc94a5063182108),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step124261 : Forces 13 101 11 [1,3,8,0,5,0,6,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124262 : Forces 13 101 11 [1,3,8,10,5,0,6,7,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step124263 : Forces 13 101 11 [1,3,8,0,5,10,6,7,0,9,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a326250292714930949488e41862083102),(909,p 0x3262d45494a02908),(1363,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step124264 : Forces 13 101 11 [1,3,8,0,5,0,6,7,10,9,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b50c5a462d054931468a41852082902),(2,p 0xc98b50c5a462d04c831458a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124265 : Forces 13 101 11 [1,3,8,0,5,0,6,7,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68019 : Forces 13 101 10 [1,3,8,0,5,0,6,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step124261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124262⟩, True.intro⟩, step124263⟩, True.intro⟩, True.intro⟩, step124264⟩, True.intro⟩, step124265⟩, True.intro⟩
  decide +kernel

theorem step68020 : Forces 13 101 10 [1,3,8,0,5,0,6,7,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32003 : Forces 13 101 9 [1,3,8,0,5,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step68015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68016⟩, True.intro⟩, step68017⟩, True.intro⟩, True.intro⟩, step68018⟩, step68019⟩, step68020⟩, True.intro⟩
  decide +kernel

theorem step32004 : Forces 13 101 9 [1,3,0,8,5,0,6,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step32005 : Forces 13 101 9 [1,3,0,0,5,8,6,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step68021 : Forces 13 101 10 [1,3,0,0,5,0,6,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step68022 : Forces 13 101 10 [1,3,9,0,5,0,6,7,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step68023 : Forces 13 101 10 [1,3,0,9,5,0,6,7,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step68024 : Forces 13 101 10 [1,3,0,0,5,9,6,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step68025 : Forces 13 101 10 [1,3,0,0,5,0,6,7,8,9,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0990628f2c518828c2),(834,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124266 : Forces 13 101 11 [1,3,0,0,5,0,6,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step124267 : Forces 13 101 11 [1,3,10,0,5,0,6,7,8,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step124268 : Forces 13 101 11 [1,3,0,10,5,0,6,7,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124269 : Forces 13 101 11 [1,3,0,0,5,10,6,7,8,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step124270 : Forces 13 101 11 [1,3,0,0,5,0,6,7,8,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step68026 : Forces 13 101 10 [1,3,0,0,5,0,6,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step124266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124267⟩, step124268⟩, True.intro⟩, step124269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32006 : Forces 13 101 9 [1,3,0,0,5,0,6,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step68021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68022⟩, step68023⟩, True.intro⟩, step68024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68025⟩, step68026⟩, True.intro⟩
  decide +kernel

theorem step68027 : Forces 13 101 10 [1,3,0,0,5,0,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step68028 : Forces 13 101 10 [1,3,9,0,5,0,6,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step124271 : Forces 13 101 11 [1,3,0,9,5,0,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124272 : Forces 13 101 11 [1,3,10,9,5,0,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step124273 : Forces 13 101 11 [1,3,0,9,5,10,6,7,0,8,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124274 : Forces 13 101 11 [1,3,0,9,5,0,6,7,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198081 : Forces 13 101 12 [1,3,0,9,5,0,6,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198082 : Forces 13 101 12 [1,3,11,9,5,0,6,7,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step436202 : Forces 13 101 16 [1,3,0,9,5,11,6,7,0,8,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436203 : Forces 13 101 16 [1,3,15,9,5,11,6,7,0,8,10,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436204 : Forces 13 101 16 [1,3,0,9,5,11,6,7,15,8,10,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step413628 : Forces 13 101 15 [1,3,0,9,5,11,6,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step436202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367962 : Forces 13 101 14 [1,3,0,9,5,11,6,7,0,8,10,2] [] Required := by
  refine advance 3 5 ?_ step413628
  decide +kernel

theorem step287854 : Forces 13 101 13 [1,3,0,9,5,11,6,7,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step367962
  decide +kernel

theorem step198083 : Forces 13 101 12 [1,3,0,9,5,11,6,7,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step287854
  decide +kernel

theorem step198084 : Forces 13 101 12 [1,3,0,9,5,0,6,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step124275 : Forces 13 101 11 [1,3,0,9,5,0,6,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step198081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198082⟩, True.intro⟩, True.intro⟩, step198083⟩, True.intro⟩, True.intro⟩, step198084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68029 : Forces 13 101 10 [1,3,0,9,5,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step124271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124272⟩, True.intro⟩, True.intro⟩, step124273⟩, True.intro⟩, True.intro⟩, step124274⟩, True.intro⟩, step124275⟩, True.intro⟩
  decide +kernel

theorem step68030 : Forces 13 101 10 [1,3,0,0,5,9,6,7,0,8,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step68031 : Forces 13 101 10 [1,3,0,0,5,0,6,7,9,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0990628f2c518828c2),(834,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124276 : Forces 13 101 11 [1,3,0,0,5,0,6,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124277 : Forces 13 101 11 [1,3,10,0,5,0,6,7,0,8,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step287855 : Forces 13 101 13 [1,3,0,10,5,0,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287856 : Forces 13 101 13 [1,3,12,10,5,0,6,7,0,8,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step287857 : Forces 13 101 13 [1,3,0,10,5,12,6,7,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step287858 : Forces 13 101 13 [1,3,0,10,5,0,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198085 : Forces 13 101 12 [1,3,0,10,5,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step287855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287856⟩, True.intro⟩, True.intro⟩, step287857⟩, True.intro⟩, True.intro⟩, step287858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124278 : Forces 13 101 11 [1,3,0,10,5,0,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198085
  decide +kernel

theorem step287859 : Forces 13 101 13 [1,3,0,0,5,10,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step287860 : Forces 13 101 13 [1,3,12,0,5,10,6,7,0,8,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step287861 : Forces 13 101 13 [1,3,0,12,5,10,6,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287862 : Forces 13 101 13 [1,3,0,0,5,10,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198086 : Forces 13 101 12 [1,3,0,0,5,10,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step287859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287860⟩, step287861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124279 : Forces 13 101 11 [1,3,0,0,5,10,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198086
  decide +kernel

theorem step124280 : Forces 13 101 11 [1,3,0,0,5,0,6,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68032 : Forces 13 101 10 [1,3,0,0,5,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step124276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124277⟩, step124278⟩, True.intro⟩, step124279⟩, True.intro⟩, True.intro⟩, step124280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32007 : Forces 13 101 9 [1,3,0,0,5,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step68027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68028⟩, step68029⟩, True.intro⟩, step68030⟩, True.intro⟩, True.intro⟩, step68031⟩, True.intro⟩, step68032⟩, True.intro⟩
  decide +kernel

theorem step68033 : Forces 13 101 10 [1,3,0,0,5,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step68034 : Forces 13 101 10 [1,3,9,0,5,0,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step198087 : Forces 13 101 12 [1,3,0,9,5,0,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198088 : Forces 13 101 12 [1,3,11,9,5,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287863 : Forces 13 101 13 [1,3,0,9,5,11,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287864 : Forces 13 101 13 [1,3,12,9,5,11,6,7,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step287865 : Forces 13 101 13 [1,3,0,9,5,11,6,7,12,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step287866 : Forces 13 101 13 [1,3,0,9,5,11,6,7,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step198089 : Forces 13 101 12 [1,3,0,9,5,11,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step287863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287865⟩, step287866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287867 : Forces 13 101 13 [1,3,0,9,5,0,6,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287868 : Forces 13 101 13 [1,3,12,9,5,0,6,7,11,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step287869 : Forces 13 101 13 [1,3,0,9,5,12,6,7,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step287870 : Forces 13 101 13 [1,3,0,9,5,0,6,7,11,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step198090 : Forces 13 101 12 [1,3,0,9,5,0,6,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step287867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287868⟩, True.intro⟩, True.intro⟩, step287869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287871 : Forces 13 101 13 [1,3,0,9,5,0,6,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287872 : Forces 13 101 13 [1,3,12,9,5,0,6,7,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step436205 : Forces 13 101 16 [1,3,0,9,5,12,6,7,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436206 : Forces 13 101 16 [1,3,15,9,5,12,6,7,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436207 : Forces 13 101 16 [1,3,0,9,5,12,6,7,15,11,8,2] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step413629 : Forces 13 101 15 [1,3,0,9,5,12,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step436205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367963 : Forces 13 101 14 [1,3,0,9,5,12,6,7,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step413629
  decide +kernel

theorem step287873 : Forces 13 101 13 [1,3,0,9,5,12,6,7,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step367963
  decide +kernel

theorem step287874 : Forces 13 101 13 [1,3,0,9,5,0,6,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198091 : Forces 13 101 12 [1,3,0,9,5,0,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step287871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287872⟩, True.intro⟩, True.intro⟩, step287873⟩, True.intro⟩, True.intro⟩, step287874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124281 : Forces 13 101 11 [1,3,0,9,5,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step198087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198088⟩, True.intro⟩, True.intro⟩, step198089⟩, True.intro⟩, True.intro⟩, step198090⟩, step198091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68035 : Forces 13 101 10 [1,3,0,9,5,0,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124281
  decide +kernel

theorem step198092 : Forces 13 101 12 [1,3,0,0,5,9,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198093 : Forces 13 101 12 [1,3,11,0,5,9,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step287875 : Forces 13 101 13 [1,3,0,11,5,9,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287876 : Forces 13 101 13 [1,3,12,11,5,9,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step287877 : Forces 13 101 13 [1,3,0,11,5,9,6,7,12,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step287878 : Forces 13 101 13 [1,3,0,11,5,9,6,7,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step198094 : Forces 13 101 12 [1,3,0,11,5,9,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step287875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287877⟩, step287878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198095 : Forces 13 101 12 [1,3,0,0,5,9,6,7,11,0,8,2] [] Required := by
  refine priced 10000 [(204,p 0xc98a48c520628e294614a29344718838c2),(1633,p 0xc94a48d1c318818c2),(612,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step198096 : Forces 13 101 12 [1,3,0,0,5,9,6,7,0,11,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step124282 : Forces 13 101 11 [1,3,0,0,5,9,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step198092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198093⟩, step198094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198095⟩, step198096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68036 : Forces 13 101 10 [1,3,0,0,5,9,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124282
  decide +kernel

theorem step198097 : Forces 13 101 12 [1,3,0,0,5,0,6,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step287879 : Forces 13 101 13 [1,3,11,0,5,0,6,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step287880 : Forces 13 101 13 [1,3,11,12,5,0,6,7,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step287881 : Forces 13 101 13 [1,3,11,0,5,12,6,7,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step287882 : Forces 13 101 13 [1,3,11,0,5,0,6,7,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step198098 : Forces 13 101 12 [1,3,11,0,5,0,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step287879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287880⟩, True.intro⟩, step287881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198099 : Forces 13 101 12 [1,3,0,11,5,0,6,7,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step198100 : Forces 13 101 12 [1,3,0,0,5,11,6,7,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step198101 : Forces 13 101 12 [1,3,0,0,5,0,6,7,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124283 : Forces 13 101 11 [1,3,0,0,5,0,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step198097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198098⟩, step198099⟩, True.intro⟩, step198100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68037 : Forces 13 101 10 [1,3,0,0,5,0,6,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124283
  decide +kernel

theorem step198102 : Forces 13 101 12 [1,3,0,0,5,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step287883 : Forces 13 101 13 [1,3,11,0,5,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step287884 : Forces 13 101 13 [1,3,11,12,5,0,6,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287885 : Forces 13 101 13 [1,3,11,0,5,12,6,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step287886 : Forces 13 101 13 [1,3,11,0,5,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198103 : Forces 13 101 12 [1,3,11,0,5,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step287883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287884⟩, True.intro⟩, step287885⟩, True.intro⟩, True.intro⟩, step287886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287887 : Forces 13 101 13 [1,3,0,11,5,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287888 : Forces 13 101 13 [1,3,12,11,5,0,6,7,0,9,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step287889 : Forces 13 101 13 [1,3,0,11,5,12,6,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step287890 : Forces 13 101 13 [1,3,0,11,5,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198104 : Forces 13 101 12 [1,3,0,11,5,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step287887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287888⟩, True.intro⟩, True.intro⟩, step287889⟩, True.intro⟩, True.intro⟩, step287890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198105 : Forces 13 101 12 [1,3,0,0,5,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step287891 : Forces 13 101 13 [1,3,0,0,5,0,6,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step287892 : Forces 13 101 13 [1,3,12,0,5,0,6,7,11,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step287893 : Forces 13 101 13 [1,3,0,12,5,0,6,7,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287894 : Forces 13 101 13 [1,3,0,0,5,12,6,7,11,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step198106 : Forces 13 101 12 [1,3,0,0,5,0,6,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step287891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287892⟩, step287893⟩, True.intro⟩, step287894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124284 : Forces 13 101 11 [1,3,0,0,5,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step198102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198103⟩, step198104⟩, True.intro⟩, step198105⟩, True.intro⟩, True.intro⟩, step198106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68038 : Forces 13 101 10 [1,3,0,0,5,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124284
  decide +kernel

theorem step32008 : Forces 13 101 9 [1,3,0,0,5,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step68033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68034⟩, step68035⟩, True.intro⟩, step68036⟩, True.intro⟩, True.intro⟩, step68037⟩, step68038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14407 : Forces 13 101 8 [1,3,0,0,5,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32003⟩, step32004⟩, True.intro⟩, step32005⟩, True.intro⟩, True.intro⟩, step32006⟩, step32007⟩, step32008⟩, True.intro⟩
  decide +kernel

end Pure13L101
