import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14209 : Forces 13 101 8 [1,0,0,0,0,0,4,0,0,6,2,3] [7] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step14210 : Forces 13 101 8 [1,7,0,0,0,0,4,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 11 8 ?_
  decide +kernel

theorem step66335 : Forces 13 101 10 [1,0,7,0,0,0,4,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step66336 : Forces 13 101 10 [1,9,7,0,0,0,4,0,0,6,2,3] [] Required := by
  refine priced 10001 [(118,p 0x1964c41c89e58a41842082102),(470,p 0x1954941c89e58a41842082102),(1177,p 0x5d121071e6962106),(588,p 0x4d121071e5962106),(1176,p 0x1344841c7962108)] ?_
  decide +kernel

theorem step66337 : Forces 13 101 10 [1,0,7,9,0,0,4,0,0,6,2,3] [] Required := by
  refine priced 10002 [(417,p 0x1964c41c8a239481ca3162882),(833,p 0x194c841c89e294814a3122082),(833,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step121490 : Forces 13 101 11 [1,0,7,0,9,0,4,0,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step121491 : Forces 13 101 11 [1,10,7,0,9,0,4,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step121492 : Forces 13 101 11 [1,0,7,10,9,0,4,0,0,6,2,3] [] Required := by
  refine priced 20 [(1,p 0xcb2620e44831439881cc3162882),(1,p 0x32890838f1cc50e1882),(1,p 0xaa2420e1cc60e1882),(2,p 0x9a2420e1cc60a1082)] ?_
  decide +kernel

theorem step121493 : Forces 13 101 11 [1,0,7,0,9,10,4,0,0,6,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step121494 : Forces 13 101 11 [1,0,7,0,9,0,4,10,0,6,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c990628f1883162882),(715,p 0x94a4398c10840a1082),(1428,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step121495 : Forces 13 101 11 [1,0,7,0,9,0,4,0,10,6,2,3] [] Required := by
  refine priced 10001 [(588,p 0x54941c78e628d14830e1882),(1177,p 0x54941c78e628b14830e1882),(588,p 0x44841c78e628b14830e1882)] ?_
  decide +kernel

theorem step66338 : Forces 13 101 10 [1,0,7,0,9,0,4,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step121490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121491⟩, True.intro⟩, step121492⟩, True.intro⟩, step121493⟩, True.intro⟩, step121494⟩, step121495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66339 : Forces 13 101 10 [1,0,7,0,0,9,4,0,0,6,2,3] [] Required := by
  refine priced 10001 [(833,p 0x194c841c420c3cd14830e1882),(834,p 0x194c841c420c3cb10830e1882),(1666,p 0x9a2420e2c910830a1082)] ?_
  decide +kernel

theorem step66340 : Forces 13 101 10 [1,0,7,0,0,0,4,9,0,6,2,3] [] Required := by
  refine priced 9998 [(263,p 0x19312818939344f1883162882),(263,p 0x19312818939344f1883122082),(263,p 0x19312818939144f1883122082),(2369,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step66341 : Forces 13 101 10 [1,0,7,0,0,0,4,0,9,6,2,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step31318 : Forces 13 101 9 [1,0,7,0,0,0,4,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step66335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66336⟩, True.intro⟩, step66337⟩, step66338⟩, step66339⟩, True.intro⟩, step66340⟩, step66341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14211 : Forces 13 101 8 [1,0,7,0,0,0,4,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step31318
  decide +kernel

theorem step14212 : Forces 13 101 8 [1,0,0,7,0,0,4,0,0,6,2,3] [] Required := by
  refine priced 4 [(1,p 0x2e890838f2c529048a1082),(1,p 0x26890838f2c529048a1082)] ?_
  decide +kernel

theorem step66342 : Forces 13 101 10 [1,0,0,0,7,0,4,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step66343 : Forces 13 101 10 [1,9,0,0,7,0,4,0,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c78e628b24318818c2),(833,p 0x26890838f18c51618c6),(833,p 0x9a2420e18c61618c6),(1667,p 0x21081218c6)] ?_
  decide +kernel

theorem step121496 : Forces 13 101 11 [1,0,9,0,7,0,4,0,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step121497 : Forces 13 101 11 [1,10,9,0,7,0,4,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step121498 : Forces 13 101 11 [1,0,9,10,7,0,4,0,0,6,2,3] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step121499 : Forces 13 101 11 [1,0,9,0,7,10,4,0,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x653210710830d14830e1882),(208,p 0x653210710830910830e1882),(625,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step121500 : Forces 13 101 11 [1,0,9,0,7,0,4,10,0,6,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c990628f1883162882),(715,p 0x94a4398c10840a1082),(1428,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step121501 : Forces 13 101 11 [1,0,9,0,7,0,4,0,10,6,2,3] [] Required := by
  refine priced 10001 [(588,p 0x54941c78e628d14830e1882),(1177,p 0x54941c78e628b14830e1882),(588,p 0x44841c78e628b14830e1882)] ?_
  decide +kernel

theorem step66344 : Forces 13 101 10 [1,0,9,0,7,0,4,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step121496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121497⟩, True.intro⟩, step121498⟩, True.intro⟩, step121499⟩, True.intro⟩, step121500⟩, step121501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66345 : Forces 13 101 10 [1,0,0,9,7,0,4,0,0,6,2,3] [] Required := by
  refine priced 10004 [(417,p 0x1964c41c89062873106962882),(833,p 0xca2420e3c731458e1882),(1250,p 0x26890838731838a1082),(417,p 0x26890838631838a1082)] ?_
  decide +kernel

theorem step66346 : Forces 13 101 10 [1,0,0,0,7,9,4,0,0,6,2,3] [] Required := by
  refine priced 10001 [(833,p 0xca6420e21061a48e1882),(834,p 0x65121071638a1082),(2500,p 0x4d121071638a1082)] ?_
  decide +kernel

theorem step66347 : Forces 13 101 10 [1,0,0,0,7,0,4,9,0,6,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939120c51e6962882),(1429,p 0x12948d18c51238a1082),(714,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step66348 : Forces 13 101 10 [1,0,0,0,7,0,4,0,9,6,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc98839320c51e7962882),(357,p 0x990838f1cc51a58e1882),(1429,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step31319 : Forces 13 101 9 [1,0,0,0,7,0,4,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step66342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66343⟩, step66344⟩, step66345⟩, True.intro⟩, step66346⟩, True.intro⟩, step66347⟩, step66348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14213 : Forces 13 101 8 [1,0,0,0,7,0,4,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step31319
  decide +kernel

theorem step14214 : Forces 13 101 8 [1,0,0,0,0,7,4,0,0,6,2,3] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step14215 : Forces 13 101 8 [1,0,0,0,0,0,4,7,0,6,2,3] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step14216 : Forces 13 101 8 [1,0,0,0,0,0,4,0,7,6,2,3] [] Required := by
  refine priced 10002 [(139,p 0x193107329a27962882),(278,p 0x1525072279e58e1882),(1944,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step6749 : Forces 13 101 7 [1,0,0,0,0,0,4,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step14209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14210⟩, step14211⟩, step14212⟩, step14213⟩, step14214⟩, True.intro⟩, step14215⟩, step14216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6750 : Forces 13 101 7 [1,0,0,0,0,0,0,4,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e5962882),(1,p 0x196494a09a279a4922082),(1,p 0x194c94a089e69638e1882)] ?_
  decide +kernel

theorem step31320 : Forces 13 101 9 [1,6,0,0,0,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step66349 : Forces 13 101 10 [1,6,8,0,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step121502 : Forces 13 101 11 [1,6,8,9,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step193763 : Forces 13 101 12 [1,6,8,9,10,0,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step282399 : Forces 13 101 13 [1,6,8,9,10,11,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282400 : Forces 13 101 13 [1,6,8,9,10,11,12,4,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step365157 : Forces 13 101 14 [1,6,8,9,10,11,0,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365158 : Forces 13 101 14 [1,6,8,9,10,11,13,4,12,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step365159 : Forces 13 101 14 [1,6,8,9,10,11,0,4,12,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step282401 : Forces 13 101 13 [1,6,8,9,10,11,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365158⟩, True.intro⟩, True.intro⟩, step365159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282402 : Forces 13 101 13 [1,6,8,9,10,11,0,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193764 : Forces 13 101 12 [1,6,8,9,10,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282400⟩, True.intro⟩, step282401⟩, step282402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193765 : Forces 13 101 12 [1,6,8,9,10,0,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193766 : Forces 13 101 12 [1,6,8,9,10,0,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193767 : Forces 13 101 12 [1,6,8,9,10,0,0,4,0,11,2,3] [] Required := by
  refine priced 9999 [(588,p 0xc9894134463143188),(2353,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step121503 : Forces 13 101 11 [1,6,8,9,10,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193764⟩, step193765⟩, True.intro⟩, step193766⟩, step193767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193768 : Forces 13 101 12 [1,6,8,9,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step282403 : Forces 13 101 13 [1,6,8,9,11,10,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282404 : Forces 13 101 13 [1,6,8,9,11,10,12,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x194c94a04a4e),(1666,p 0xca64a50),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step365160 : Forces 13 101 14 [1,6,8,9,11,10,0,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365161 : Forces 13 101 14 [1,6,8,9,11,10,13,4,12,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step365162 : Forces 13 101 14 [1,6,8,9,11,10,0,4,12,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step282405 : Forces 13 101 13 [1,6,8,9,11,10,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365161⟩, True.intro⟩, True.intro⟩, step365162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282406 : Forces 13 101 13 [1,6,8,9,11,10,0,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193769 : Forces 13 101 12 [1,6,8,9,11,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282404⟩, True.intro⟩, step282405⟩, step282406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193770 : Forces 13 101 12 [1,6,8,9,0,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193771 : Forces 13 101 12 [1,6,8,9,0,10,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193772 : Forces 13 101 12 [1,6,8,9,0,10,0,4,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb92941120e61a2948)] ?_
  decide +kernel

theorem step121504 : Forces 13 101 11 [1,6,8,9,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193769⟩, True.intro⟩, step193770⟩, True.intro⟩, step193771⟩, step193772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121505 : Forces 13 101 11 [1,6,8,9,0,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121506 : Forces 13 101 11 [1,6,8,9,0,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121507 : Forces 13 101 11 [1,6,8,9,0,0,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66350 : Forces 13 101 10 [1,6,8,9,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121503⟩, step121504⟩, step121505⟩, True.intro⟩, step121506⟩, step121507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121508 : Forces 13 101 11 [1,6,8,0,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step193773 : Forces 13 101 12 [1,6,8,10,9,0,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step282407 : Forces 13 101 13 [1,6,8,10,9,11,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282408 : Forces 13 101 13 [1,6,8,10,9,11,12,4,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step365163 : Forces 13 101 14 [1,6,8,10,9,11,0,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365164 : Forces 13 101 14 [1,6,8,10,9,11,13,4,12,0,2,3] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step365165 : Forces 13 101 14 [1,6,8,10,9,11,0,4,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step282409 : Forces 13 101 13 [1,6,8,10,9,11,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365164⟩, True.intro⟩, True.intro⟩, step365165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282410 : Forces 13 101 13 [1,6,8,10,9,11,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193774 : Forces 13 101 12 [1,6,8,10,9,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282408⟩, True.intro⟩, step282409⟩, step282410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193775 : Forces 13 101 12 [1,6,8,10,9,0,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193776 : Forces 13 101 12 [1,6,8,10,9,0,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193777 : Forces 13 101 12 [1,6,8,10,9,0,0,4,0,11,2,3] [] Required := by
  refine priced 9999 [(588,p 0xc9894134463143188),(2353,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step121509 : Forces 13 101 11 [1,6,8,10,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193774⟩, step193775⟩, True.intro⟩, step193776⟩, step193777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193778 : Forces 13 101 12 [1,6,8,0,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step193779 : Forces 13 101 12 [1,6,8,11,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step193780 : Forces 13 101 12 [1,6,8,0,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193781 : Forces 13 101 12 [1,6,8,0,9,10,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193782 : Forces 13 101 12 [1,6,8,0,9,10,0,4,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step121510 : Forces 13 101 11 [1,6,8,0,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193779⟩, True.intro⟩, True.intro⟩, step193780⟩, True.intro⟩, step193781⟩, step193782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121511 : Forces 13 101 11 [1,6,8,0,9,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121512 : Forces 13 101 11 [1,6,8,0,9,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121513 : Forces 13 101 11 [1,6,8,0,9,0,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66351 : Forces 13 101 10 [1,6,8,0,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121509⟩, True.intro⟩, step121510⟩, step121511⟩, True.intro⟩, step121512⟩, step121513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121514 : Forces 13 101 11 [1,6,8,0,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step193783 : Forces 13 101 12 [1,6,8,10,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step282411 : Forces 13 101 13 [1,6,8,10,11,9,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282412 : Forces 13 101 13 [1,6,8,10,11,9,12,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step365166 : Forces 13 101 14 [1,6,8,10,11,9,0,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365167 : Forces 13 101 14 [1,6,8,10,11,9,13,4,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step365168 : Forces 13 101 14 [1,6,8,10,11,9,0,4,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step282413 : Forces 13 101 13 [1,6,8,10,11,9,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365167⟩, True.intro⟩, True.intro⟩, step365168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282414 : Forces 13 101 13 [1,6,8,10,11,9,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193784 : Forces 13 101 12 [1,6,8,10,11,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282412⟩, True.intro⟩, step282413⟩, step282414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193785 : Forces 13 101 12 [1,6,8,10,0,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193786 : Forces 13 101 12 [1,6,8,10,0,9,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193787 : Forces 13 101 12 [1,6,8,10,0,9,0,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step121515 : Forces 13 101 11 [1,6,8,10,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193784⟩, True.intro⟩, step193785⟩, True.intro⟩, step193786⟩, step193787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193788 : Forces 13 101 12 [1,6,8,0,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step193789 : Forces 13 101 12 [1,6,8,11,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step193790 : Forces 13 101 12 [1,6,8,0,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193791 : Forces 13 101 12 [1,6,8,0,10,9,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193792 : Forces 13 101 12 [1,6,8,0,10,9,0,4,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step121516 : Forces 13 101 11 [1,6,8,0,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193789⟩, True.intro⟩, True.intro⟩, step193790⟩, True.intro⟩, step193791⟩, step193792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121517 : Forces 13 101 11 [1,6,8,0,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121518 : Forces 13 101 11 [1,6,8,0,0,9,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121519 : Forces 13 101 11 [1,6,8,0,0,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66352 : Forces 13 101 10 [1,6,8,0,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121515⟩, step121516⟩, True.intro⟩, step121517⟩, True.intro⟩, step121518⟩, step121519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121520 : Forces 13 101 11 [1,6,8,0,0,0,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step121521 : Forces 13 101 11 [1,6,8,10,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x32992940949c89a2948),(1,p 0x5d325281a294a)] ?_
  decide +kernel

theorem step193793 : Forces 13 101 12 [1,6,8,0,10,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step282415 : Forces 13 101 13 [1,6,8,11,10,0,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step282416 : Forces 13 101 13 [1,6,8,11,10,12,9,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step282417 : Forces 13 101 13 [1,6,8,11,10,0,9,4,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step282418 : Forces 13 101 13 [1,6,8,11,10,0,9,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193794 : Forces 13 101 12 [1,6,8,11,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282416⟩, True.intro⟩, True.intro⟩, step282417⟩, step282418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282419 : Forces 13 101 13 [1,6,8,0,10,11,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step282420 : Forces 13 101 13 [1,6,8,12,10,11,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step282421 : Forces 13 101 13 [1,6,8,0,10,11,9,4,12,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step282422 : Forces 13 101 13 [1,6,8,0,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193795 : Forces 13 101 12 [1,6,8,0,10,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282421⟩, step282422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193796 : Forces 13 101 12 [1,6,8,0,10,0,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193797 : Forces 13 101 12 [1,6,8,0,10,0,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121522 : Forces 13 101 11 [1,6,8,0,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193794⟩, True.intro⟩, step193795⟩, True.intro⟩, True.intro⟩, step193796⟩, step193797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193798 : Forces 13 101 12 [1,6,8,0,0,10,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step193799 : Forces 13 101 12 [1,6,8,11,0,10,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step282423 : Forces 13 101 13 [1,6,8,0,11,10,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step282424 : Forces 13 101 13 [1,6,8,12,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step282425 : Forces 13 101 13 [1,6,8,0,11,10,9,4,12,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step282426 : Forces 13 101 13 [1,6,8,0,11,10,9,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193800 : Forces 13 101 12 [1,6,8,0,11,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282425⟩, step282426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193801 : Forces 13 101 12 [1,6,8,0,0,10,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step193802 : Forces 13 101 12 [1,6,8,0,0,10,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121523 : Forces 13 101 11 [1,6,8,0,0,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193799⟩, step193800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193801⟩, step193802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121524 : Forces 13 101 11 [1,6,8,0,0,0,9,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121525 : Forces 13 101 11 [1,6,8,0,0,0,9,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66353 : Forces 13 101 10 [1,6,8,0,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121521⟩, step121522⟩, step121523⟩, True.intro⟩, True.intro⟩, step121524⟩, step121525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121526 : Forces 13 101 11 [1,6,8,0,0,0,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step193803 : Forces 13 101 12 [1,6,8,10,0,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step193804 : Forces 13 101 12 [1,6,8,10,11,0,0,4,9,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a4134463143188),(4445,p 0x1e318c)] ?_
  decide +kernel

theorem step282427 : Forces 13 101 13 [1,6,8,10,0,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step282428 : Forces 13 101 13 [1,6,8,10,12,11,0,4,9,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482641cc),(4445,p 0x39ce)] ?_
  decide +kernel

theorem step282429 : Forces 13 101 13 [1,6,8,10,0,11,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step282430 : Forces 13 101 13 [1,6,8,10,0,11,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193805 : Forces 13 101 12 [1,6,8,10,0,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282428⟩, True.intro⟩, step282429⟩, True.intro⟩, True.intro⟩, step282430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193806 : Forces 13 101 12 [1,6,8,10,0,0,11,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step193807 : Forces 13 101 12 [1,6,8,10,0,0,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121527 : Forces 13 101 11 [1,6,8,10,0,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193804⟩, step193805⟩, step193806⟩, True.intro⟩, True.intro⟩, step193807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193808 : Forces 13 101 12 [1,6,8,0,10,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step193809 : Forces 13 101 12 [1,6,8,11,10,0,0,4,9,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a4134463143188),(4445,p 0x1e318c)] ?_
  decide +kernel

theorem step282431 : Forces 13 101 13 [1,6,8,0,10,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step445757 : Forces 13 101 17 [1,6,8,12,10,11,0,4,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445758 : Forces 13 101 17 [1,6,8,12,10,11,16,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step445759 : Forces 13 101 17 [1,6,8,12,10,11,0,4,9,16,2,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step435815 : Forces 13 101 16 [1,6,8,12,10,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step445757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445758⟩, True.intro⟩, True.intro⟩, step445759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412192 : Forces 13 101 15 [1,6,8,12,10,11,0,4,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435815
  decide +kernel

theorem step365169 : Forces 13 101 14 [1,6,8,12,10,11,0,4,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step412192
  decide +kernel

theorem step282432 : Forces 13 101 13 [1,6,8,12,10,11,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365169
  decide +kernel

theorem step282433 : Forces 13 101 13 [1,6,8,0,10,11,12,4,9,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step282434 : Forces 13 101 13 [1,6,8,0,10,11,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193810 : Forces 13 101 12 [1,6,8,0,10,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282432⟩, True.intro⟩, True.intro⟩, step282433⟩, True.intro⟩, True.intro⟩, step282434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193811 : Forces 13 101 12 [1,6,8,0,10,0,11,4,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193812 : Forces 13 101 12 [1,6,8,0,10,0,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121528 : Forces 13 101 11 [1,6,8,0,10,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193809⟩, True.intro⟩, step193810⟩, step193811⟩, True.intro⟩, True.intro⟩, step193812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193813 : Forces 13 101 12 [1,6,8,0,0,10,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step282435 : Forces 13 101 13 [1,6,8,11,0,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step445760 : Forces 13 101 17 [1,6,8,11,12,10,0,4,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445761 : Forces 13 101 17 [1,6,8,11,12,10,16,4,9,0,2,3] [] Required := by
  refine collision 0 4 5 7 26 ?_
  decide +kernel

theorem step445762 : Forces 13 101 17 [1,6,8,11,12,10,0,4,9,16,2,3] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step435816 : Forces 13 101 16 [1,6,8,11,12,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step445760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445761⟩, True.intro⟩, True.intro⟩, step445762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412193 : Forces 13 101 15 [1,6,8,11,12,10,0,4,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435816
  decide +kernel

theorem step365170 : Forces 13 101 14 [1,6,8,11,12,10,0,4,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step412193
  decide +kernel

theorem step282436 : Forces 13 101 13 [1,6,8,11,12,10,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365170
  decide +kernel

theorem step282437 : Forces 13 101 13 [1,6,8,11,0,10,12,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step282438 : Forces 13 101 13 [1,6,8,11,0,10,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193814 : Forces 13 101 12 [1,6,8,11,0,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282436⟩, True.intro⟩, step282437⟩, True.intro⟩, True.intro⟩, step282438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282439 : Forces 13 101 13 [1,6,8,0,11,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step445763 : Forces 13 101 17 [1,6,8,12,11,10,0,4,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445764 : Forces 13 101 17 [1,6,8,12,11,10,16,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step445765 : Forces 13 101 17 [1,6,8,12,11,10,0,4,9,16,2,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step435817 : Forces 13 101 16 [1,6,8,12,11,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step445763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445764⟩, True.intro⟩, True.intro⟩, step445765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412194 : Forces 13 101 15 [1,6,8,12,11,10,0,4,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435817
  decide +kernel

theorem step365171 : Forces 13 101 14 [1,6,8,12,11,10,0,4,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step412194
  decide +kernel

theorem step282440 : Forces 13 101 13 [1,6,8,12,11,10,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365171
  decide +kernel

theorem step282441 : Forces 13 101 13 [1,6,8,0,11,10,12,4,9,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step282442 : Forces 13 101 13 [1,6,8,0,11,10,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step193815 : Forces 13 101 12 [1,6,8,0,11,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282440⟩, True.intro⟩, True.intro⟩, step282441⟩, True.intro⟩, True.intro⟩, step282442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193816 : Forces 13 101 12 [1,6,8,0,0,10,11,4,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step193817 : Forces 13 101 12 [1,6,8,0,0,10,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121529 : Forces 13 101 11 [1,6,8,0,0,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193814⟩, step193815⟩, True.intro⟩, step193816⟩, True.intro⟩, True.intro⟩, step193817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121530 : Forces 13 101 11 [1,6,8,0,0,0,10,4,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121531 : Forces 13 101 11 [1,6,8,0,0,0,0,4,9,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66354 : Forces 13 101 10 [1,6,8,0,0,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121527⟩, step121528⟩, step121529⟩, step121530⟩, True.intro⟩, True.intro⟩, step121531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66355 : Forces 13 101 10 [1,6,8,0,0,0,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step31321 : Forces 13 101 9 [1,6,8,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66350⟩, step66351⟩, step66352⟩, step66353⟩, True.intro⟩, step66354⟩, step66355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66356 : Forces 13 101 10 [1,6,0,8,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step121532 : Forces 13 101 11 [1,6,9,8,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step193818 : Forces 13 101 12 [1,6,9,8,10,0,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step282443 : Forces 13 101 13 [1,6,9,8,10,11,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282444 : Forces 13 101 13 [1,6,9,8,10,11,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282445 : Forces 13 101 13 [1,6,9,8,10,11,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282446 : Forces 13 101 13 [1,6,9,8,10,11,0,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193819 : Forces 13 101 12 [1,6,9,8,10,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282444⟩, True.intro⟩, step282445⟩, step282446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193820 : Forces 13 101 12 [1,6,9,8,10,0,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193821 : Forces 13 101 12 [1,6,9,8,10,0,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step193822 : Forces 13 101 12 [1,6,9,8,10,0,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121533 : Forces 13 101 11 [1,6,9,8,10,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193819⟩, step193820⟩, True.intro⟩, step193821⟩, step193822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193823 : Forces 13 101 12 [1,6,9,8,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step282447 : Forces 13 101 13 [1,6,9,8,11,10,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282448 : Forces 13 101 13 [1,6,9,8,11,10,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282449 : Forces 13 101 13 [1,6,9,8,11,10,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282450 : Forces 13 101 13 [1,6,9,8,11,10,0,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193824 : Forces 13 101 12 [1,6,9,8,11,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282448⟩, True.intro⟩, step282449⟩, step282450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193825 : Forces 13 101 12 [1,6,9,8,0,10,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193826 : Forces 13 101 12 [1,6,9,8,0,10,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step193827 : Forces 13 101 12 [1,6,9,8,0,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121534 : Forces 13 101 11 [1,6,9,8,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193824⟩, True.intro⟩, step193825⟩, True.intro⟩, step193826⟩, step193827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193828 : Forces 13 101 12 [1,6,9,8,0,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step193829 : Forces 13 101 12 [1,6,9,8,11,0,10,4,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0xca64a50252722318a),(1,p 0x174c94a0318c)] ?_
  decide +kernel

theorem step193830 : Forces 13 101 12 [1,6,9,8,0,11,10,4,0,0,2,3] [] Required := by
  refine priced 9999 [(1667,p 0xca64a5025271a2948),(1666,p 0xca64a502527162948)] ?_
  decide +kernel

theorem step193831 : Forces 13 101 12 [1,6,9,8,0,0,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step193832 : Forces 13 101 12 [1,6,9,8,0,0,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121535 : Forces 13 101 11 [1,6,9,8,0,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193829⟩, step193830⟩, True.intro⟩, True.intro⟩, step193831⟩, step193832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193833 : Forces 13 101 12 [1,6,9,8,0,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step282451 : Forces 13 101 13 [1,6,9,8,11,0,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step282452 : Forces 13 101 13 [1,6,9,8,11,12,0,4,10,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step282453 : Forces 13 101 13 [1,6,9,8,11,0,12,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282454 : Forces 13 101 13 [1,6,9,8,11,0,0,4,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193834 : Forces 13 101 12 [1,6,9,8,11,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282452⟩, step282453⟩, True.intro⟩, True.intro⟩, step282454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282455 : Forces 13 101 13 [1,6,9,8,0,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step282456 : Forces 13 101 13 [1,6,9,8,12,11,0,4,10,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step282457 : Forces 13 101 13 [1,6,9,8,0,11,12,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282458 : Forces 13 101 13 [1,6,9,8,0,11,0,4,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193835 : Forces 13 101 12 [1,6,9,8,0,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282456⟩, True.intro⟩, step282457⟩, True.intro⟩, True.intro⟩, step282458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193836 : Forces 13 101 12 [1,6,9,8,0,0,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193837 : Forces 13 101 12 [1,6,9,8,0,0,0,4,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121536 : Forces 13 101 11 [1,6,9,8,0,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193834⟩, step193835⟩, step193836⟩, True.intro⟩, True.intro⟩, step193837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121537 : Forces 13 101 11 [1,6,9,8,0,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66357 : Forces 13 101 10 [1,6,9,8,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121533⟩, step121534⟩, step121535⟩, True.intro⟩, step121536⟩, step121537⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
