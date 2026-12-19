import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30250 : Forces 13 101 9 [1,0,7,0,0,5,0,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step118201 : Forces 13 101 11 [1,8,7,0,0,5,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step118202 : Forces 13 101 11 [1,8,7,10,0,5,0,0,3,0,2,4] [] Required := by
  refine priced 10004 [(455,p 0x19314932992730f1ca40c51852882942),(227,p 0x64c524ba649cc3c62902946),(682,p 0x64c5249a649cc3c62902946)] ?_
  decide +kernel

theorem step118203 : Forces 13 101 11 [1,8,7,0,10,5,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118204 : Forces 13 101 11 [1,8,7,0,0,5,10,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188405 : Forces 13 101 12 [1,8,7,0,0,5,0,10,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step188406 : Forces 13 101 12 [1,8,7,11,0,5,0,10,3,0,2,4] [] Required := by
  refine priced 9997 [(222,p 0xc98a48c52099273131ca40c51862883142),(222,p 0x3262922d482649cc3c62903146),(889,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step188407 : Forces 13 101 12 [1,8,7,0,11,5,0,10,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step188408 : Forces 13 101 12 [1,8,7,0,0,5,11,10,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188409 : Forces 13 101 12 [1,8,7,0,0,5,0,10,3,11,2,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step118205 : Forces 13 101 11 [1,8,7,0,0,5,0,10,3,0,2,4] [] Required := by
  refine splitGap ?_ step188405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188406⟩, step188407⟩, True.intro⟩, step188408⟩, True.intro⟩, True.intro⟩, step188409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118206 : Forces 13 101 11 [1,8,7,0,0,5,0,0,3,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step64078 : Forces 13 101 10 [1,8,7,0,0,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118202⟩, step118203⟩, True.intro⟩, step118204⟩, step118205⟩, True.intro⟩, step118206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30251 : Forces 13 101 9 [1,8,7,0,0,5,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64078
  decide +kernel

theorem step30252 : Forces 13 101 9 [1,0,7,8,0,5,0,0,3,0,2,4] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step64079 : Forces 13 101 10 [1,0,7,0,8,5,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step188410 : Forces 13 101 12 [1,9,7,0,8,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188411 : Forces 13 101 12 [1,9,7,11,8,5,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step188412 : Forces 13 101 12 [1,9,7,0,8,5,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188413 : Forces 13 101 12 [1,9,7,0,8,5,0,11,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188414 : Forces 13 101 12 [1,9,7,0,8,5,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118207 : Forces 13 101 11 [1,9,7,0,8,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188411⟩, True.intro⟩, True.intro⟩, step188412⟩, step188413⟩, True.intro⟩, step188414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64080 : Forces 13 101 10 [1,9,7,0,8,5,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118207
  decide +kernel

theorem step64081 : Forces 13 101 10 [1,0,7,9,8,5,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118208 : Forces 13 101 11 [1,0,7,0,8,5,9,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step276108 : Forces 13 101 13 [1,10,7,0,8,5,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276109 : Forces 13 101 13 [1,10,7,12,8,5,9,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step276110 : Forces 13 101 13 [1,10,7,0,8,5,9,12,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b52068a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step276111 : Forces 13 101 13 [1,10,7,0,8,5,9,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188415 : Forces 13 101 12 [1,10,7,0,8,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276110⟩, True.intro⟩, step276111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118209 : Forces 13 101 11 [1,10,7,0,8,5,9,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step188415
  decide +kernel

theorem step118210 : Forces 13 101 11 [1,0,7,10,8,5,9,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118211 : Forces 13 101 11 [1,0,7,0,8,5,9,10,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step118212 : Forces 13 101 11 [1,0,7,0,8,5,9,0,3,10,2,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step64082 : Forces 13 101 10 [1,0,7,0,8,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118209⟩, True.intro⟩, step118210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118211⟩, True.intro⟩, step118212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64083 : Forces 13 101 10 [1,0,7,0,8,5,0,9,3,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step64084 : Forces 13 101 10 [1,0,7,0,8,5,0,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f1483162882),(1,p 0x4d320e60e728d1083122082),(1,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step30253 : Forces 13 101 9 [1,0,7,0,8,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64080⟩, True.intro⟩, step64081⟩, True.intro⟩, True.intro⟩, step64082⟩, step64083⟩, True.intro⟩, step64084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64085 : Forces 13 101 10 [1,0,7,0,0,5,8,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64086 : Forces 13 101 10 [1,9,7,0,0,5,8,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1250,p 0x193149264a0e25061e68a41842082102),(417,p 0x64c52499283894187962106),(833,p 0x294a)] ?_
  decide +kernel

theorem step64087 : Forces 13 101 10 [1,0,7,9,0,5,8,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step118213 : Forces 13 101 11 [1,0,7,0,9,5,8,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step276112 : Forces 13 101 13 [1,10,7,0,9,5,8,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276113 : Forces 13 101 13 [1,10,7,12,9,5,8,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step276114 : Forces 13 101 13 [1,10,7,0,9,5,8,12,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b52068a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step276115 : Forces 13 101 13 [1,10,7,0,9,5,8,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188416 : Forces 13 101 12 [1,10,7,0,9,5,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276114⟩, True.intro⟩, step276115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118214 : Forces 13 101 11 [1,10,7,0,9,5,8,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step188416
  decide +kernel

theorem step118215 : Forces 13 101 11 [1,0,7,10,9,5,8,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118216 : Forces 13 101 11 [1,0,7,0,9,5,8,10,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step118217 : Forces 13 101 11 [1,0,7,0,9,5,8,0,3,10,2,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step64088 : Forces 13 101 10 [1,0,7,0,9,5,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118214⟩, True.intro⟩, step118215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118216⟩, True.intro⟩, step118217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64089 : Forces 13 101 10 [1,0,7,0,0,5,8,9,3,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step64090 : Forces 13 101 10 [1,0,7,0,0,5,8,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f1483162882),(1,p 0x4c941c420c3cd1083122082),(1,p 0x990838d14840e1882)] ?_
  decide +kernel

theorem step30254 : Forces 13 101 9 [1,0,7,0,0,5,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64086⟩, True.intro⟩, step64087⟩, step64088⟩, True.intro⟩, True.intro⟩, step64089⟩, True.intro⟩, step64090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30255 : Forces 13 101 9 [1,0,7,0,0,5,0,8,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step30256 : Forces 13 101 9 [1,0,7,0,0,5,0,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f1483162882),(1,p 0x9a641cc3cd1083122082),(1,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step13927 : Forces 13 101 8 [1,0,7,0,0,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30251⟩, True.intro⟩, step30252⟩, step30253⟩, True.intro⟩, step30254⟩, step30255⟩, True.intro⟩, step30256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13928 : Forces 13 101 8 [1,0,0,7,0,5,0,0,3,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x64c524ca649cc3c72906922082),(417,p 0x64c5249a649cc3c72906922082)] ?_
  decide +kernel

theorem step30257 : Forces 13 101 9 [1,0,0,0,7,5,0,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step118218 : Forces 13 101 11 [1,8,0,0,7,5,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step188417 : Forces 13 101 12 [1,8,10,0,7,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188418 : Forces 13 101 12 [1,8,10,11,7,5,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step361506 : Forces 13 101 14 [1,8,10,0,7,5,11,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361507 : Forces 13 101 14 [1,8,10,13,7,5,11,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step361508 : Forces 13 101 14 [1,8,10,0,7,5,11,13,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step361509 : Forces 13 101 14 [1,8,10,0,7,5,11,0,3,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step276116 : Forces 13 101 13 [1,8,10,0,7,5,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361508⟩, True.intro⟩, step361509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188419 : Forces 13 101 12 [1,8,10,0,7,5,11,0,3,0,2,4] [] Required := by
  refine advance 4 6 ?_ step276116
  decide +kernel

theorem step188420 : Forces 13 101 12 [1,8,10,0,7,5,0,11,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188421 : Forces 13 101 12 [1,8,10,0,7,5,0,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x32992730839478c41852082902),(1,p 0x2688e73073943108),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step118219 : Forces 13 101 11 [1,8,10,0,7,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188418⟩, True.intro⟩, True.intro⟩, step188419⟩, step188420⟩, True.intro⟩, step188421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118220 : Forces 13 101 11 [1,8,0,10,7,5,0,0,3,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730839439c834518828c2),(417,p 0xc98a4934c739839ca24318818c2)] ?_
  decide +kernel

theorem step188422 : Forces 13 101 12 [1,8,0,0,7,5,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step361510 : Forces 13 101 14 [1,8,11,0,7,5,10,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361511 : Forces 13 101 14 [1,8,11,13,7,5,10,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step361512 : Forces 13 101 14 [1,8,11,0,7,5,10,13,3,0,2,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step361513 : Forces 13 101 14 [1,8,11,0,7,5,10,0,3,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step276117 : Forces 13 101 13 [1,8,11,0,7,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361512⟩, True.intro⟩, step361513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188423 : Forces 13 101 12 [1,8,11,0,7,5,10,0,3,0,2,4] [] Required := by
  refine advance 4 6 ?_ step276117
  decide +kernel

theorem step188424 : Forces 13 101 12 [1,8,0,11,7,5,10,0,3,0,2,4] [] Required := by
  refine priced 10001 [(727,p 0x64c524c9283894184a0a34518828c2),(91,p 0x3262925c941c420c34518828c2),(455,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step188425 : Forces 13 101 12 [1,8,0,0,7,5,10,11,3,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0x19314918a40f34518828c2),(278,p 0x19314918a40f34418820c2),(555,p 0x19314918a40d34418820c2)] ?_
  decide +kernel

theorem step188426 : Forces 13 101 12 [1,8,0,0,7,5,10,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x324a0e250610828f34518828c2),(1,p 0x990838d1c318818c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step118221 : Forces 13 101 11 [1,8,0,0,7,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188423⟩, step188424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188425⟩, True.intro⟩, step188426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118222 : Forces 13 101 11 [1,8,0,0,7,5,0,10,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step118223 : Forces 13 101 11 [1,8,0,0,7,5,0,0,3,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step64091 : Forces 13 101 10 [1,8,0,0,7,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118219⟩, step118220⟩, True.intro⟩, True.intro⟩, step118221⟩, step118222⟩, True.intro⟩, step118223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30258 : Forces 13 101 9 [1,8,0,0,7,5,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64091
  decide +kernel

theorem step64092 : Forces 13 101 10 [1,0,8,0,7,5,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step188427 : Forces 13 101 12 [1,9,8,0,7,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188428 : Forces 13 101 12 [1,9,8,11,7,5,0,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step361514 : Forces 13 101 14 [1,9,8,0,7,5,11,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361515 : Forces 13 101 14 [1,9,8,13,7,5,11,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step361516 : Forces 13 101 14 [1,9,8,0,7,5,11,13,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step361517 : Forces 13 101 14 [1,9,8,0,7,5,11,0,3,13,2,4] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step276118 : Forces 13 101 13 [1,9,8,0,7,5,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361516⟩, True.intro⟩, step361517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188429 : Forces 13 101 12 [1,9,8,0,7,5,11,0,3,0,2,4] [] Required := by
  refine advance 4 6 ?_ step276118
  decide +kernel

theorem step188430 : Forces 13 101 12 [1,9,8,0,7,5,0,11,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188431 : Forces 13 101 12 [1,9,8,0,7,5,0,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118224 : Forces 13 101 11 [1,9,8,0,7,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188428⟩, True.intro⟩, True.intro⟩, step188429⟩, step188430⟩, True.intro⟩, step188431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64093 : Forces 13 101 10 [1,9,8,0,7,5,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118224
  decide +kernel

theorem step64094 : Forces 13 101 10 [1,0,8,9,7,5,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step64095 : Forces 13 101 10 [1,0,8,0,7,5,9,0,3,0,2,4] [] Required := by
  refine priced 10000 [(476,p 0x193149325a0e250612828f1c831a3082),(159,p 0xc98a493250710830d14830e1882),(476,p 0xc98a493250710830d10830e1882),(159,p 0x64c524992838d10830e1882)] ?_
  decide +kernel

theorem step64096 : Forces 13 101 10 [1,0,8,0,7,5,0,9,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step64097 : Forces 13 101 10 [1,0,8,0,7,5,0,0,3,9,2,4] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step30259 : Forces 13 101 9 [1,0,8,0,7,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64093⟩, True.intro⟩, step64094⟩, True.intro⟩, True.intro⟩, step64095⟩, step64096⟩, True.intro⟩, step64097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30260 : Forces 13 101 9 [1,0,0,8,7,5,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(247,p 0x32629265924e612728739069a3082),(123,p 0x32629265324e612728739069a3082),(247,p 0x32629265324e61272873906962882),(618,p 0x1931492698e730739458e1882)] ?_
  decide +kernel

theorem step30261 : Forces 13 101 9 [1,0,0,0,7,5,8,0,3,0,2,4] [] Required := by
  refine priced 10001 [(667,p 0x32629264941c4a0c25051e6962882),(666,p 0xc98a49325071a48e1882),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step30262 : Forces 13 101 9 [1,0,0,0,7,5,0,8,3,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step30263 : Forces 13 101 9 [1,0,0,0,7,5,0,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc20e51e5962882),(1,p 0x9a641cc1ce51a4922082),(1,p 0x4d11ce61638e1882)] ?_
  decide +kernel

theorem step13929 : Forces 13 101 8 [1,0,0,0,7,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30258⟩, step30259⟩, step30260⟩, True.intro⟩, True.intro⟩, step30261⟩, step30262⟩, True.intro⟩, step30263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30264 : Forces 13 101 9 [1,0,0,0,0,5,7,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step118225 : Forces 13 101 11 [1,8,0,0,0,5,7,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step118226 : Forces 13 101 11 [1,8,10,0,0,5,7,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e68841842082102)] ?_
  decide +kernel

theorem step118227 : Forces 13 101 11 [1,8,0,10,0,5,7,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step188432 : Forces 13 101 12 [1,8,0,0,10,5,7,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step361518 : Forces 13 101 14 [1,8,11,0,10,5,7,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361519 : Forces 13 101 14 [1,8,11,13,10,5,7,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step361520 : Forces 13 101 14 [1,8,11,0,10,5,7,13,3,0,2,4] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361521 : Forces 13 101 14 [1,8,11,0,10,5,7,0,3,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step276119 : Forces 13 101 13 [1,8,11,0,10,5,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361520⟩, True.intro⟩, step361521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188433 : Forces 13 101 12 [1,8,11,0,10,5,7,0,3,0,2,4] [] Required := by
  refine advance 5 7 ?_ step276119
  decide +kernel

theorem step188434 : Forces 13 101 12 [1,8,0,11,10,5,7,0,3,0,2,4] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(417,p 0x3262924c941c420c24418820c2),(417,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step188435 : Forces 13 101 12 [1,8,0,0,10,5,7,11,3,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0x19314918a40f34518828c2),(278,p 0x19314918a40f34418820c2),(555,p 0x19314918a40d34418820c2)] ?_
  decide +kernel

theorem step188436 : Forces 13 101 12 [1,8,0,0,10,5,7,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x324a0e250610828f34518828c2),(1,p 0x990838d1c318818c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step118228 : Forces 13 101 11 [1,8,0,0,10,5,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188433⟩, step188434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188435⟩, True.intro⟩, step188436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118229 : Forces 13 101 11 [1,8,0,0,0,5,7,10,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step118230 : Forces 13 101 11 [1,8,0,0,0,5,7,0,3,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step64098 : Forces 13 101 10 [1,8,0,0,0,5,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118226⟩, step118227⟩, step118228⟩, True.intro⟩, True.intro⟩, step118229⟩, True.intro⟩, step118230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30265 : Forces 13 101 9 [1,8,0,0,0,5,7,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64098
  decide +kernel

theorem step30266 : Forces 13 101 9 [1,0,8,0,0,5,7,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3cd1483122082),(556,p 0x3262924c941c4a0c3cd10830e1882),(555,p 0x14a50a1082)] ?_
  decide +kernel

theorem step30267 : Forces 13 101 9 [1,0,0,8,0,5,7,0,3,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step30268 : Forces 13 101 9 [1,0,0,0,8,5,7,0,3,0,2,4] [] Required := by
  refine priced 9998 [(769,p 0x32629254941c4a0c21051e6922082),(769,p 0x193149264a0e21061a48e1882),(770,p 0x38a1082)] ?_
  decide +kernel

theorem step30269 : Forces 13 101 9 [1,0,0,0,0,5,7,8,3,0,2,4] [] Required := by
  refine priced 10002 [(441,p 0xc98a48c52099e69a2082),(147,p 0xc98a48c52079a4922082),(687,p 0x64c52479a4922082),(49,p 0x64c52479a38e1882),(147,p 0xa94a48629438e1882)] ?_
  decide +kernel

theorem step30270 : Forces 13 101 9 [1,0,0,0,0,5,7,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92838941889e5962882),(1,p 0x992838841879a4922082),(1,p 0x4c841c69638e1882)] ?_
  decide +kernel

theorem step13930 : Forces 13 101 8 [1,0,0,0,0,5,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30265⟩, step30266⟩, step30267⟩, step30268⟩, True.intro⟩, True.intro⟩, step30269⟩, True.intro⟩, step30270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13931 : Forces 13 101 8 [1,0,0,0,0,5,0,7,3,0,2,4] [] Required := by
  refine priced 10001 [(278,p 0x64c52462904c93989a269a3082),(833,p 0x64c52462904c939889a5922082),(278,p 0x1ce71238a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step13932 : Forces 13 101 8 [1,0,0,0,0,5,0,0,3,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step13933 : Forces 13 101 8 [1,0,0,0,0,0,5,0,3,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
