import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31196 : Forces 13 101 9 [1,0,7,0,6,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step121277 : Forces 13 101 11 [1,8,7,0,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step121278 : Forces 13 101 11 [1,8,7,10,6,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step121279 : Forces 13 101 11 [1,8,7,0,6,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step193363 : Forces 13 101 12 [1,8,7,0,6,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step193364 : Forces 13 101 12 [1,8,7,11,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step193365 : Forces 13 101 12 [1,8,7,0,6,11,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step281822 : Forces 13 101 13 [1,8,7,0,6,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281823 : Forces 13 101 13 [1,8,7,12,6,0,4,10,11,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step281824 : Forces 13 101 13 [1,8,7,0,6,12,4,10,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281825 : Forces 13 101 13 [1,8,7,0,6,0,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193366 : Forces 13 101 12 [1,8,7,0,6,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281823⟩, True.intro⟩, step281824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193367 : Forces 13 101 12 [1,8,7,0,6,0,4,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121280 : Forces 13 101 11 [1,8,7,0,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193364⟩, True.intro⟩, step193365⟩, True.intro⟩, True.intro⟩, step193366⟩, step193367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193368 : Forces 13 101 12 [1,8,7,0,6,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193369 : Forces 13 101 12 [1,8,7,11,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step193370 : Forces 13 101 12 [1,8,7,0,6,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step193371 : Forces 13 101 12 [1,8,7,0,6,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193372 : Forces 13 101 12 [1,8,7,0,6,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121281 : Forces 13 101 11 [1,8,7,0,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193369⟩, True.intro⟩, step193370⟩, True.intro⟩, step193371⟩, True.intro⟩, step193372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121282 : Forces 13 101 11 [1,8,7,0,6,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66086 : Forces 13 101 10 [1,8,7,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121278⟩, True.intro⟩, step121279⟩, True.intro⟩, step121280⟩, step121281⟩, step121282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31197 : Forces 13 101 9 [1,8,7,0,6,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66086
  decide +kernel

theorem step31198 : Forces 13 101 9 [1,0,7,8,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step66087 : Forces 13 101 10 [1,0,7,0,6,8,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step66088 : Forces 13 101 10 [1,9,7,0,6,8,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0x19653250712830841478e41852082902),(476,p 0x194d12107162106),(2858,p 0x5d344841c2108),(3333,p 0x4a52)] ?_
  decide +kernel

theorem step66089 : Forces 13 101 10 [1,0,7,9,6,8,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step66090 : Forces 13 101 10 [1,0,7,0,6,8,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step121283 : Forces 13 101 11 [1,0,7,0,6,8,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121284 : Forces 13 101 11 [1,10,7,0,6,8,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step121285 : Forces 13 101 11 [1,0,7,10,6,8,4,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121286 : Forces 13 101 11 [1,0,7,0,6,8,4,10,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step121287 : Forces 13 101 11 [1,0,7,0,6,8,4,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step66091 : Forces 13 101 10 [1,0,7,0,6,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121284⟩, True.intro⟩, step121285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121286⟩, True.intro⟩, step121287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66092 : Forces 13 101 10 [1,0,7,0,6,8,4,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31199 : Forces 13 101 9 [1,0,7,0,6,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66088⟩, True.intro⟩, step66089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66090⟩, step66091⟩, step66092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66093 : Forces 13 101 10 [1,0,7,0,6,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step193373 : Forces 13 101 12 [1,9,7,0,6,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step193374 : Forces 13 101 12 [1,9,7,11,6,0,4,8,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193375 : Forces 13 101 12 [1,9,7,0,6,11,4,8,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step364728 : Forces 13 101 14 [1,9,7,0,6,0,4,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364729 : Forces 13 101 14 [1,9,7,13,6,0,4,8,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step364730 : Forces 13 101 14 [1,9,7,0,6,13,4,8,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step364731 : Forces 13 101 14 [1,9,7,0,6,0,4,8,11,13,2,3] [] Required := by
  refine priced 11 [(1,p 0x4c831478a41852082902),(1,p 0x73182108)] ?_
  decide +kernel

theorem step281826 : Forces 13 101 13 [1,9,7,0,6,0,4,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step364728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364729⟩, True.intro⟩, step364730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193376 : Forces 13 101 12 [1,9,7,0,6,0,4,8,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281826
  decide +kernel

theorem step193377 : Forces 13 101 12 [1,9,7,0,6,0,4,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121288 : Forces 13 101 11 [1,9,7,0,6,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step193373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193374⟩, True.intro⟩, step193375⟩, True.intro⟩, True.intro⟩, step193376⟩, step193377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66094 : Forces 13 101 10 [1,9,7,0,6,0,4,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121288
  decide +kernel

theorem step121289 : Forces 13 101 11 [1,0,7,9,6,0,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step121290 : Forces 13 101 11 [1,10,7,9,6,0,4,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step121291 : Forces 13 101 11 [1,0,7,9,6,10,4,8,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step121292 : Forces 13 101 11 [1,0,7,9,6,0,4,8,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step121293 : Forces 13 101 11 [1,0,7,9,6,0,4,8,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66095 : Forces 13 101 10 [1,0,7,9,6,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step121289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121291⟩, True.intro⟩, True.intro⟩, step121292⟩, step121293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66096 : Forces 13 101 10 [1,0,7,0,6,9,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66097 : Forces 13 101 10 [1,0,7,0,6,0,4,8,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step121294 : Forces 13 101 11 [1,0,7,0,6,0,4,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step121295 : Forces 13 101 11 [1,10,7,0,6,0,4,8,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121296 : Forces 13 101 11 [1,0,7,10,6,0,4,8,0,9,2,3] [] Required := by
  refine priced 10002 [(682,p 0x64c4a0624e4c831439881cc3162882),(1136,p 0x4a521cc60e1882),(227,p 0x318c)] ?_
  decide +kernel

theorem step121297 : Forces 13 101 11 [1,0,7,0,6,10,4,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step121298 : Forces 13 101 11 [1,0,7,0,6,0,4,8,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step66098 : Forces 13 101 10 [1,0,7,0,6,0,4,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step121294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121295⟩, True.intro⟩, step121296⟩, True.intro⟩, step121297⟩, True.intro⟩, True.intro⟩, step121298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31200 : Forces 13 101 9 [1,0,7,0,6,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step66093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66094⟩, True.intro⟩, step66095⟩, True.intro⟩, step66096⟩, True.intro⟩, True.intro⟩, step66097⟩, step66098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66099 : Forces 13 101 10 [1,0,7,0,6,0,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step193378 : Forces 13 101 12 [1,9,7,0,6,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193379 : Forces 13 101 12 [1,9,7,11,6,0,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193380 : Forces 13 101 12 [1,9,7,0,6,11,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step281827 : Forces 13 101 13 [1,9,7,0,6,0,4,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281828 : Forces 13 101 13 [1,9,7,12,6,0,4,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step281829 : Forces 13 101 13 [1,9,7,0,6,12,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281830 : Forces 13 101 13 [1,9,7,0,6,0,4,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193381 : Forces 13 101 12 [1,9,7,0,6,0,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step281827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281828⟩, True.intro⟩, step281829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193382 : Forces 13 101 12 [1,9,7,0,6,0,4,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121299 : Forces 13 101 11 [1,9,7,0,6,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193379⟩, True.intro⟩, step193380⟩, True.intro⟩, step193381⟩, True.intro⟩, step193382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66100 : Forces 13 101 10 [1,9,7,0,6,0,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121299
  decide +kernel

theorem step66101 : Forces 13 101 10 [1,0,7,9,6,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step121300 : Forces 13 101 11 [1,0,7,0,6,9,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step281831 : Forces 13 101 13 [1,10,7,0,6,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281832 : Forces 13 101 13 [1,10,7,12,6,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step411986 : Forces 13 101 15 [1,10,7,0,6,9,4,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411987 : Forces 13 101 15 [1,10,7,14,6,9,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step411988 : Forces 13 101 15 [1,10,7,0,6,9,4,12,8,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364732 : Forces 13 101 14 [1,10,7,0,6,9,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281833 : Forces 13 101 13 [1,10,7,0,6,9,4,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364732
  decide +kernel

theorem step281834 : Forces 13 101 13 [1,10,7,0,6,9,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193383 : Forces 13 101 12 [1,10,7,0,6,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281833⟩, True.intro⟩, step281834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121301 : Forces 13 101 11 [1,10,7,0,6,9,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step193383
  decide +kernel

theorem step121302 : Forces 13 101 11 [1,0,7,10,6,9,4,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121303 : Forces 13 101 11 [1,0,7,0,6,9,4,10,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step121304 : Forces 13 101 11 [1,0,7,0,6,9,4,0,8,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66102 : Forces 13 101 10 [1,0,7,0,6,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121301⟩, True.intro⟩, step121302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121303⟩, True.intro⟩, step121304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66103 : Forces 13 101 10 [1,0,7,0,6,0,4,9,8,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66104 : Forces 13 101 10 [1,0,7,0,6,0,4,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step31201 : Forces 13 101 9 [1,0,7,0,6,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step66099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66100⟩, True.intro⟩, step66101⟩, True.intro⟩, step66102⟩, True.intro⟩, step66103⟩, True.intro⟩, step66104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66105 : Forces 13 101 10 [1,0,7,0,6,0,4,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step66106 : Forces 13 101 10 [1,9,7,0,6,0,4,0,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step66107 : Forces 13 101 10 [1,0,7,9,6,0,4,0,0,8,2,3] [] Required := by
  refine priced 9998 [(256,p 0xcb2620e44831441881cc3162882),(1026,p 0x653250722398a18c4122082),(128,p 0x26890838f18c50e1882),(641,p 0x9a2420e18c60a1082)] ?_
  decide +kernel

theorem step66108 : Forces 13 101 10 [1,0,7,0,6,9,4,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step66109 : Forces 13 101 10 [1,0,7,0,6,0,4,9,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66110 : Forces 13 101 10 [1,0,7,0,6,0,4,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step31202 : Forces 13 101 9 [1,0,7,0,6,0,4,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step66105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66106⟩, True.intro⟩, step66107⟩, True.intro⟩, step66108⟩, True.intro⟩, step66109⟩, step66110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14179 : Forces 13 101 8 [1,0,7,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31197⟩, True.intro⟩, step31198⟩, True.intro⟩, step31199⟩, True.intro⟩, step31200⟩, step31201⟩, step31202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31203 : Forces 13 101 9 [1,0,0,7,6,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step121305 : Forces 13 101 11 [1,8,0,7,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121306 : Forces 13 101 11 [1,8,10,7,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step121307 : Forces 13 101 11 [1,8,0,7,6,10,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(196,p 0x19659310712830941442083c618830c2),(980,p 0xcb29928388418420a2c418820c2),(589,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step193384 : Forces 13 101 12 [1,8,0,7,6,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step193385 : Forces 13 101 12 [1,8,11,7,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step193386 : Forces 13 101 12 [1,8,0,7,6,11,4,10,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x65931281893894984a4a3c518828c2),(3,p 0x196494a04a4e2c418820c2),(1,p 0x6494a418c6)] ?_
  decide +kernel

theorem step281835 : Forces 13 101 13 [1,8,0,7,6,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281836 : Forces 13 101 13 [1,8,12,7,6,0,4,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step281837 : Forces 13 101 13 [1,8,0,7,6,12,4,10,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step281838 : Forces 13 101 13 [1,8,0,7,6,0,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193387 : Forces 13 101 12 [1,8,0,7,6,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281836⟩, True.intro⟩, True.intro⟩, step281837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193388 : Forces 13 101 12 [1,8,0,7,6,0,4,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121308 : Forces 13 101 11 [1,8,0,7,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193385⟩, True.intro⟩, True.intro⟩, step193386⟩, True.intro⟩, True.intro⟩, step193387⟩, step193388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193389 : Forces 13 101 12 [1,8,0,7,6,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193390 : Forces 13 101 12 [1,8,11,7,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step281839 : Forces 13 101 13 [1,8,0,7,6,11,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281840 : Forces 13 101 13 [1,8,12,7,6,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step281841 : Forces 13 101 13 [1,8,0,7,6,11,4,12,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step281842 : Forces 13 101 13 [1,8,0,7,6,11,4,0,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193391 : Forces 13 101 12 [1,8,0,7,6,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281841⟩, True.intro⟩, step281842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281843 : Forces 13 101 13 [1,8,0,7,6,0,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281844 : Forces 13 101 13 [1,8,12,7,6,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step281845 : Forces 13 101 13 [1,8,0,7,6,12,4,11,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step281846 : Forces 13 101 13 [1,8,0,7,6,0,4,11,10,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193392 : Forces 13 101 12 [1,8,0,7,6,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step281843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281844⟩, True.intro⟩, True.intro⟩, step281845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193393 : Forces 13 101 12 [1,8,0,7,6,0,4,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121309 : Forces 13 101 11 [1,8,0,7,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193390⟩, True.intro⟩, True.intro⟩, step193391⟩, True.intro⟩, step193392⟩, True.intro⟩, step193393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193394 : Forces 13 101 12 [1,8,0,7,6,0,4,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193395 : Forces 13 101 12 [1,8,11,7,6,0,4,0,0,10,2,3] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step193396 : Forces 13 101 12 [1,8,0,7,6,11,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193397 : Forces 13 101 12 [1,8,0,7,6,0,4,11,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step411989 : Forces 13 101 15 [1,8,0,7,6,0,4,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step411990 : Forces 13 101 15 [1,8,14,7,6,0,4,0,11,10,2,3] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step445743 : Forces 13 101 17 [1,8,0,7,6,14,4,0,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445744 : Forces 13 101 17 [1,8,16,7,6,14,4,0,11,10,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step445745 : Forces 13 101 17 [1,8,0,7,6,14,4,16,11,10,2,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step435764 : Forces 13 101 16 [1,8,0,7,6,14,4,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step445743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411991 : Forces 13 101 15 [1,8,0,7,6,14,4,0,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435764
  decide +kernel

theorem step445746 : Forces 13 101 17 [1,8,0,7,6,0,4,14,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445747 : Forces 13 101 17 [1,8,16,7,6,0,4,14,11,10,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step445748 : Forces 13 101 17 [1,8,0,7,6,16,4,14,11,10,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step435765 : Forces 13 101 16 [1,8,0,7,6,0,4,14,11,10,2,3] [] Required := by
  refine splitGap ?_ step445746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445747⟩, True.intro⟩, True.intro⟩, step445748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411992 : Forces 13 101 15 [1,8,0,7,6,0,4,14,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435765
  decide +kernel

theorem step364733 : Forces 13 101 14 [1,8,0,7,6,0,4,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step411989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411990⟩, True.intro⟩, True.intro⟩, step411991⟩, True.intro⟩, step411992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281847 : Forces 13 101 13 [1,8,0,7,6,0,4,0,11,10,2,3] [] Required := by
  refine advance 3 5 ?_ step364733
  decide +kernel

theorem step193398 : Forces 13 101 12 [1,8,0,7,6,0,4,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step281847
  decide +kernel

theorem step121310 : Forces 13 101 11 [1,8,0,7,6,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step193394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193395⟩, True.intro⟩, True.intro⟩, step193396⟩, True.intro⟩, step193397⟩, step193398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66111 : Forces 13 101 10 [1,8,0,7,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121306⟩, True.intro⟩, True.intro⟩, step121307⟩, True.intro⟩, step121308⟩, step121309⟩, step121310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31204 : Forces 13 101 9 [1,8,0,7,6,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66111
  decide +kernel

theorem step31205 : Forces 13 101 9 [1,0,8,7,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step31206 : Forces 13 101 9 [1,0,0,7,6,8,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step66112 : Forces 13 101 10 [1,0,0,7,6,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step193399 : Forces 13 101 12 [1,9,0,7,6,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step411993 : Forces 13 101 15 [1,9,11,7,6,0,4,8,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step411994 : Forces 13 101 15 [1,9,11,7,6,14,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step411995 : Forces 13 101 15 [1,9,11,7,6,0,4,8,14,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c99062883103986)] ?_
  decide +kernel

theorem step435766 : Forces 13 101 16 [1,9,11,7,6,0,4,8,0,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435767 : Forces 13 101 16 [1,9,11,7,6,15,4,8,0,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step435768 : Forces 13 101 16 [1,9,11,7,6,0,4,8,15,14,2,3] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step411996 : Forces 13 101 15 [1,9,11,7,6,0,4,8,0,14,2,3] [] Required := by
  refine splitGap ?_ step435766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435767⟩, True.intro⟩, True.intro⟩, step435768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364734 : Forces 13 101 14 [1,9,11,7,6,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step411993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411994⟩, True.intro⟩, True.intro⟩, step411995⟩, step411996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281848 : Forces 13 101 13 [1,9,11,7,6,0,4,8,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step364734
  decide +kernel

theorem step193400 : Forces 13 101 12 [1,9,11,7,6,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281848
  decide +kernel

theorem step193401 : Forces 13 101 12 [1,9,0,7,6,11,4,8,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x65931281893894984a4a3c518828c2),(3,p 0x196494a04a4e2c418820c2),(1,p 0x6494a418c6)] ?_
  decide +kernel

theorem step193402 : Forces 13 101 12 [1,9,0,7,6,0,4,8,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step193403 : Forces 13 101 12 [1,9,0,7,6,0,4,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121311 : Forces 13 101 11 [1,9,0,7,6,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step193399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193400⟩, True.intro⟩, True.intro⟩, step193401⟩, True.intro⟩, True.intro⟩, step193402⟩, step193403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66113 : Forces 13 101 10 [1,9,0,7,6,0,4,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121311
  decide +kernel

theorem step66114 : Forces 13 101 10 [1,0,9,7,6,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb24a50252722398a18c4162882),(416,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step66115 : Forces 13 101 10 [1,0,0,7,6,9,4,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step66116 : Forces 13 101 10 [1,0,0,7,6,0,4,8,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66117 : Forces 13 101 10 [1,0,0,7,6,0,4,8,0,9,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c89062873106962882),(1429,p 0x4a5234631438a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step31207 : Forces 13 101 9 [1,0,0,7,6,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step66112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66113⟩, step66114⟩, True.intro⟩, True.intro⟩, step66115⟩, True.intro⟩, True.intro⟩, step66116⟩, step66117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66118 : Forces 13 101 10 [1,0,0,7,6,0,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step193404 : Forces 13 101 12 [1,9,0,7,6,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193405 : Forces 13 101 12 [1,9,11,7,6,0,4,0,8,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step193406 : Forces 13 101 12 [1,9,0,7,6,11,4,0,8,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0xc98a499310712830941442083c518828c2),(778,p 0x3262924c941c420c2c418820c2),(222,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step193407 : Forces 13 101 12 [1,9,0,7,6,0,4,11,8,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step193408 : Forces 13 101 12 [1,9,0,7,6,0,4,0,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121312 : Forces 13 101 11 [1,9,0,7,6,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193405⟩, True.intro⟩, True.intro⟩, step193406⟩, True.intro⟩, step193407⟩, True.intro⟩, step193408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66119 : Forces 13 101 10 [1,9,0,7,6,0,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121312
  decide +kernel

theorem step66120 : Forces 13 101 10 [1,0,9,7,6,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66121 : Forces 13 101 10 [1,0,0,7,6,9,4,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step66122 : Forces 13 101 10 [1,0,0,7,6,0,4,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step66123 : Forces 13 101 10 [1,0,0,7,6,0,4,0,8,9,2,3] [] Required := by
  refine priced 10002 [(741,p 0x64b41c89062873106962882),(370,p 0x4c841c78e628631058e1882),(370,p 0x42103c631438a1082),(371,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step31208 : Forces 13 101 9 [1,0,0,7,6,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step66118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66119⟩, step66120⟩, True.intro⟩, True.intro⟩, step66121⟩, True.intro⟩, step66122⟩, True.intro⟩, step66123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31209 : Forces 13 101 9 [1,0,0,7,6,0,4,0,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step14180 : Forces 13 101 8 [1,0,0,7,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31204⟩, step31205⟩, True.intro⟩, True.intro⟩, step31206⟩, True.intro⟩, step31207⟩, step31208⟩, step31209⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
