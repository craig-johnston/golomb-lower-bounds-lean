import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7068 : Forces 13 101 7 [1,0,3,0,5,0,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f1483162882),(1,p 0x19316a329a688e628d1083122082),(1,p 0x64c5a89a689e318a14840e1882)] ?_
  decide +kernel

theorem step34357 : Forces 13 101 9 [1,6,3,0,5,0,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step34358 : Forces 13 101 9 [1,6,3,8,5,0,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step34359 : Forces 13 101 9 [1,6,3,0,5,8,0,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa990730839468c41852082902),(1,p 0xc5ac9a239ce),(2,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step34360 : Forces 13 101 9 [1,6,3,0,5,0,8,0,0,4,0,2] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x19316a2a890838f18c5122106),(1,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step34361 : Forces 13 101 9 [1,6,3,0,5,0,0,8,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941544831468c41852082902),(2,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step34362 : Forces 13 101 9 [1,6,3,0,5,0,0,0,8,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step34363 : Forces 13 101 9 [1,6,3,0,5,0,0,0,0,4,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step15325 : Forces 13 101 8 [1,6,3,0,5,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step34357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34358⟩, True.intro⟩, step34359⟩, step34360⟩, step34361⟩, step34362⟩, True.intro⟩, step34363⟩, True.intro⟩
  decide +kernel

theorem step7069 : Forces 13 101 7 [1,6,3,0,5,0,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step15325
  decide +kernel

theorem step7070 : Forces 13 101 7 [1,0,3,6,5,0,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a6418a1cc4162882),(1,p 0x64c5a8ca69a2398a18c4122082),(1,p 0x3262d44d344f18c50e1882)] ?_
  decide +kernel

theorem step15326 : Forces 13 101 8 [1,0,3,0,5,6,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step15327 : Forces 13 101 8 [1,7,3,0,5,6,0,0,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step15328 : Forces 13 101 8 [1,0,3,7,5,6,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step15329 : Forces 13 101 8 [1,0,3,0,5,6,7,0,0,4,0,2] [] Required := by
  refine priced 10003 [(50,p 0x64c5a8cb25a0e290610828f1c831a3082),(273,p 0x64c5a8cb2520e290610828f1c831a3082),(50,p 0x64c5a8cb2520e250610828d1883162882),(249,p 0x64c5a8cb2520e250610828d1883122082),(50,p 0x3262d4659290710830b1483122082),(149,p 0x19316a2a990838b14830e1882),(149,p 0x19316a2a890838b14830e1882),(149,p 0x19316a2a890838b10830e1882),(448,p 0x19316a2a890838910830e1882),(100,p 0x64c5a8aa2420e10840e1882),(49,p 0x64c5a89a2420e10840e1882),(100,p 0xc98b51321080e1882)] ?_
  decide +kernel

theorem step34364 : Forces 13 101 9 [1,0,3,0,5,6,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34365 : Forces 13 101 9 [1,8,3,0,5,6,0,7,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step34366 : Forces 13 101 9 [1,0,3,8,5,6,0,7,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34367 : Forces 13 101 9 [1,0,3,0,5,6,8,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34368 : Forces 13 101 9 [1,0,3,0,5,6,0,7,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step73488 : Forces 13 101 10 [1,0,3,0,5,6,0,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73489 : Forces 13 101 10 [1,9,3,0,5,6,0,7,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73490 : Forces 13 101 10 [1,0,3,9,5,6,0,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step73491 : Forces 13 101 10 [1,0,3,0,5,6,9,7,0,4,8,2] [] Required := by
  refine priced 10003 [(333,p 0x32625031271493112083162882),(334,p 0x3262502d2712930d1883122082),(1333,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step73492 : Forces 13 101 10 [1,0,3,0,5,6,0,7,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step34369 : Forces 13 101 9 [1,0,3,0,5,6,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step73488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73489⟩, True.intro⟩, step73490⟩, True.intro⟩, True.intro⟩, step73491⟩, True.intro⟩, step73492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15330 : Forces 13 101 8 [1,0,3,0,5,6,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step34364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34365⟩, True.intro⟩, step34366⟩, True.intro⟩, True.intro⟩, step34367⟩, True.intro⟩, step34368⟩, True.intro⟩, step34369⟩, True.intro⟩
  decide +kernel

theorem step15331 : Forces 13 101 8 [1,0,3,0,5,6,0,0,7,4,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step15332 : Forces 13 101 8 [1,0,3,0,5,6,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step7071 : Forces 13 101 7 [1,0,3,0,5,6,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step15326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15327⟩, True.intro⟩, step15328⟩, True.intro⟩, True.intro⟩, step15329⟩, step15330⟩, step15331⟩, True.intro⟩, step15332⟩, True.intro⟩
  decide +kernel

theorem step15333 : Forces 13 101 8 [1,0,3,0,5,0,6,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step15334 : Forces 13 101 8 [1,7,3,0,5,0,6,0,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8caa520e44831458a41852082902),(1429,p 0x19316a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step15335 : Forces 13 101 8 [1,0,3,7,5,0,6,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4659250726418a1cc4162882),(1,p 0x3262d4653250722398a18c4122082),(1,p 0x19316a26990838f18c50e1882)] ?_
  decide +kernel

theorem step15336 : Forces 13 101 8 [1,0,3,0,5,7,6,0,0,4,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step34370 : Forces 13 101 9 [1,0,3,0,5,0,6,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step132921 : Forces 13 101 11 [1,8,3,0,5,0,6,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step132922 : Forces 13 101 11 [1,8,3,10,5,0,6,7,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step132923 : Forces 13 101 11 [1,8,3,0,5,10,6,7,0,4,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132924 : Forces 13 101 11 [1,8,3,0,5,0,6,7,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step132925 : Forces 13 101 11 [1,8,3,0,5,0,6,7,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step73493 : Forces 13 101 10 [1,8,3,0,5,0,6,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step132921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132922⟩, True.intro⟩, step132923⟩, True.intro⟩, True.intro⟩, step132924⟩, True.intro⟩, step132925⟩, True.intro⟩
  decide +kernel

theorem step34371 : Forces 13 101 9 [1,8,3,0,5,0,6,7,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step73493
  decide +kernel

theorem step34372 : Forces 13 101 9 [1,0,3,8,5,0,6,7,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step34373 : Forces 13 101 9 [1,0,3,0,5,8,6,7,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step34374 : Forces 13 101 9 [1,0,3,0,5,0,6,7,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73494 : Forces 13 101 10 [1,0,3,0,5,0,6,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73495 : Forces 13 101 10 [1,9,3,0,5,0,6,7,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73496 : Forces 13 101 10 [1,0,3,9,5,0,6,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step73497 : Forces 13 101 10 [1,0,3,0,5,9,6,7,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step73498 : Forces 13 101 10 [1,0,3,0,5,0,6,7,9,4,8,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step34375 : Forces 13 101 9 [1,0,3,0,5,0,6,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step73494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73495⟩, True.intro⟩, step73496⟩, True.intro⟩, step73497⟩, True.intro⟩, True.intro⟩, step73498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15337 : Forces 13 101 8 [1,0,3,0,5,0,6,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step34370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34371⟩, True.intro⟩, step34372⟩, True.intro⟩, step34373⟩, True.intro⟩, True.intro⟩, step34374⟩, True.intro⟩, step34375⟩, True.intro⟩
  decide +kernel

theorem step15338 : Forces 13 101 8 [1,0,3,0,5,0,6,0,7,4,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34376 : Forces 13 101 9 [1,0,3,0,5,0,6,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step34377 : Forces 13 101 9 [1,8,3,0,5,0,6,0,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34378 : Forces 13 101 9 [1,0,3,8,5,0,6,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step34379 : Forces 13 101 9 [1,0,3,0,5,8,6,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step132926 : Forces 13 101 11 [1,0,3,0,5,0,6,8,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132927 : Forces 13 101 11 [1,10,3,0,5,0,6,8,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132928 : Forces 13 101 11 [1,0,3,10,5,0,6,8,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132929 : Forces 13 101 11 [1,0,3,0,5,10,6,8,0,4,7,2] [] Required := by
  refine priced 10004 [(303,p 0x32625031271493111c83162882),(455,p 0x19312814938d1883122082),(1212,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step132930 : Forces 13 101 11 [1,0,3,0,5,0,6,8,10,4,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step73499 : Forces 13 101 10 [1,0,3,0,5,0,6,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step132926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132927⟩, True.intro⟩, step132928⟩, True.intro⟩, step132929⟩, True.intro⟩, True.intro⟩, step132930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34380 : Forces 13 101 9 [1,0,3,0,5,0,6,8,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step73499
  decide +kernel

theorem step34381 : Forces 13 101 9 [1,0,3,0,5,0,6,0,8,4,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15339 : Forces 13 101 8 [1,0,3,0,5,0,6,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step34376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34377⟩, True.intro⟩, step34378⟩, True.intro⟩, step34379⟩, True.intro⟩, step34380⟩, step34381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7072 : Forces 13 101 7 [1,0,3,0,5,0,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step15333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15334⟩, True.intro⟩, step15335⟩, True.intro⟩, step15336⟩, True.intro⟩, step15337⟩, step15338⟩, True.intro⟩, step15339⟩, True.intro⟩
  decide +kernel

theorem step15340 : Forces 13 101 8 [1,0,3,0,5,0,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73500 : Forces 13 101 10 [1,7,3,0,5,0,0,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step73501 : Forces 13 101 10 [1,7,3,9,5,0,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step301513 : Forces 13 101 13 [1,7,3,0,5,9,0,6,0,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step301514 : Forces 13 101 13 [1,7,3,12,5,9,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step376179 : Forces 13 101 14 [1,7,3,0,5,9,12,6,0,4,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step376180 : Forces 13 101 14 [1,7,3,13,5,9,12,6,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step376181 : Forces 13 101 14 [1,7,3,0,5,9,12,6,13,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step446473 : Forces 13 101 17 [1,7,3,0,5,9,12,6,0,4,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446474 : Forces 13 101 17 [1,7,3,16,5,9,12,6,0,4,13,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step446475 : Forces 13 101 17 [1,7,3,0,5,9,12,6,16,4,13,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step438232 : Forces 13 101 16 [1,7,3,0,5,9,12,6,0,4,13,2] [] Required := by
  refine splitGap ?_ step446473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417561 : Forces 13 101 15 [1,7,3,0,5,9,12,6,0,4,13,2] [] Required := by
  refine advance 10 12 ?_ step438232
  decide +kernel

theorem step376182 : Forces 13 101 14 [1,7,3,0,5,9,12,6,0,4,13,2] [] Required := by
  refine advance 4 6 ?_ step417561
  decide +kernel

theorem step301515 : Forces 13 101 13 [1,7,3,0,5,9,12,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step376179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376181⟩, True.intro⟩, step376182⟩, True.intro⟩
  decide +kernel

theorem step301516 : Forces 13 101 13 [1,7,3,0,5,9,0,6,12,4,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step301517 : Forces 13 101 13 [1,7,3,0,5,9,0,6,0,4,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step209239 : Forces 13 101 12 [1,7,3,0,5,9,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step301513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301514⟩, True.intro⟩, True.intro⟩, step301515⟩, True.intro⟩, step301516⟩, True.intro⟩, step301517⟩, True.intro⟩
  decide +kernel

theorem step132931 : Forces 13 101 11 [1,7,3,0,5,9,0,6,0,4,0,2] [] Required := by
  refine advance 0 3 ?_ step209239
  decide +kernel

theorem step73502 : Forces 13 101 10 [1,7,3,0,5,9,0,6,0,4,0,2] [] Required := by
  refine advance 1 3 ?_ step132931
  decide +kernel

theorem step301518 : Forces 13 101 13 [1,7,3,0,5,0,9,6,0,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step301519 : Forces 13 101 13 [1,7,3,12,5,0,9,6,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step376183 : Forces 13 101 14 [1,7,3,0,5,12,9,6,0,4,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step376184 : Forces 13 101 14 [1,7,3,13,5,12,9,6,0,4,0,2] [] Required := by
  refine collision 2 5 5 7 21 ?_
  decide +kernel

theorem step376185 : Forces 13 101 14 [1,7,3,0,5,12,9,6,13,4,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step376186 : Forces 13 101 14 [1,7,3,0,5,12,9,6,0,4,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step301520 : Forces 13 101 13 [1,7,3,0,5,12,9,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step376183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376185⟩, True.intro⟩, step376186⟩, True.intro⟩
  decide +kernel

theorem step301521 : Forces 13 101 13 [1,7,3,0,5,0,9,6,12,4,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step376187 : Forces 13 101 14 [1,7,3,0,5,0,9,6,0,4,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step376188 : Forces 13 101 14 [1,7,3,13,5,0,9,6,0,4,12,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step376189 : Forces 13 101 14 [1,7,3,0,5,13,9,6,0,4,12,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step376190 : Forces 13 101 14 [1,7,3,0,5,0,9,6,13,4,12,2] [] Required := by
  refine priced 2 [(1,p 0xd18c5122106)] ?_
  decide +kernel

theorem step301522 : Forces 13 101 13 [1,7,3,0,5,0,9,6,0,4,12,2] [] Required := by
  refine splitGap ?_ step376187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376188⟩, True.intro⟩, step376189⟩, True.intro⟩, True.intro⟩, step376190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209240 : Forces 13 101 12 [1,7,3,0,5,0,9,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step301518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301519⟩, True.intro⟩, step301520⟩, True.intro⟩, True.intro⟩, step301521⟩, True.intro⟩, step301522⟩, True.intro⟩
  decide +kernel

theorem step132932 : Forces 13 101 11 [1,7,3,0,5,0,9,6,0,4,0,2] [] Required := by
  refine advance 0 3 ?_ step209240
  decide +kernel

theorem step73503 : Forces 13 101 10 [1,7,3,0,5,0,9,6,0,4,0,2] [] Required := by
  refine advance 1 3 ?_ step132932
  decide +kernel

theorem step73504 : Forces 13 101 10 [1,7,3,0,5,0,0,6,9,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step73505 : Forces 13 101 10 [1,7,3,0,5,0,0,6,0,4,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34382 : Forces 13 101 9 [1,7,3,0,5,0,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step73500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73501⟩, True.intro⟩, step73502⟩, step73503⟩, True.intro⟩, step73504⟩, True.intro⟩, step73505⟩, True.intro⟩
  decide +kernel

theorem step15341 : Forces 13 101 8 [1,7,3,0,5,0,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step34382
  decide +kernel

theorem step15342 : Forces 13 101 8 [1,0,3,7,5,0,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a6418a1cc4162882),(1,p 0x3262d46494a09a2398a18c4122082),(1,p 0x19316a264a5044f18c50e1882)] ?_
  decide +kernel

theorem step34383 : Forces 13 101 9 [1,0,3,0,5,7,0,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34384 : Forces 13 101 9 [1,8,3,0,5,7,0,6,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step34385 : Forces 13 101 9 [1,0,3,8,5,7,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34386 : Forces 13 101 9 [1,0,3,0,5,7,8,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34387 : Forces 13 101 9 [1,0,3,0,5,7,0,6,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step34388 : Forces 13 101 9 [1,0,3,0,5,7,0,6,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step15343 : Forces 13 101 8 [1,0,3,0,5,7,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step34383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34384⟩, True.intro⟩, step34385⟩, True.intro⟩, True.intro⟩, step34386⟩, True.intro⟩, step34387⟩, True.intro⟩, step34388⟩, True.intro⟩
  decide +kernel

theorem step34389 : Forces 13 101 9 [1,0,3,0,5,0,7,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step132933 : Forces 13 101 11 [1,8,3,0,5,0,7,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step132934 : Forces 13 101 11 [1,8,3,10,5,0,7,6,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step132935 : Forces 13 101 11 [1,8,3,0,5,10,7,6,0,4,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step132936 : Forces 13 101 11 [1,8,3,0,5,0,7,6,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step132937 : Forces 13 101 11 [1,8,3,0,5,0,7,6,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step73506 : Forces 13 101 10 [1,8,3,0,5,0,7,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step132933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132934⟩, True.intro⟩, step132935⟩, True.intro⟩, True.intro⟩, step132936⟩, True.intro⟩, step132937⟩, True.intro⟩
  decide +kernel

theorem step34390 : Forces 13 101 9 [1,8,3,0,5,0,7,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step73506
  decide +kernel

theorem step34391 : Forces 13 101 9 [1,0,3,8,5,0,7,6,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step34392 : Forces 13 101 9 [1,0,3,0,5,8,7,6,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step34393 : Forces 13 101 9 [1,0,3,0,5,0,7,6,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73507 : Forces 13 101 10 [1,0,3,0,5,0,7,6,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73508 : Forces 13 101 10 [1,9,3,0,5,0,7,6,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73509 : Forces 13 101 10 [1,0,3,9,5,0,7,6,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step73510 : Forces 13 101 10 [1,0,3,0,5,9,7,6,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step73511 : Forces 13 101 10 [1,0,3,0,5,0,7,6,9,4,8,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step34394 : Forces 13 101 9 [1,0,3,0,5,0,7,6,0,4,8,2] [] Required := by
  refine splitGap ?_ step73507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73508⟩, True.intro⟩, step73509⟩, True.intro⟩, step73510⟩, True.intro⟩, True.intro⟩, step73511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15344 : Forces 13 101 8 [1,0,3,0,5,0,7,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step34389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34390⟩, True.intro⟩, step34391⟩, True.intro⟩, step34392⟩, True.intro⟩, True.intro⟩, step34393⟩, True.intro⟩, step34394⟩, True.intro⟩
  decide +kernel

theorem step15345 : Forces 13 101 8 [1,0,3,0,5,0,0,6,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step34395 : Forces 13 101 9 [1,0,3,0,5,0,0,6,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step34396 : Forces 13 101 9 [1,8,3,0,5,0,0,6,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34397 : Forces 13 101 9 [1,0,3,8,5,0,0,6,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step34398 : Forces 13 101 9 [1,0,3,0,5,8,0,6,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step132938 : Forces 13 101 11 [1,0,3,0,5,0,8,6,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132939 : Forces 13 101 11 [1,10,3,0,5,0,8,6,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132940 : Forces 13 101 11 [1,0,3,10,5,0,8,6,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132941 : Forces 13 101 11 [1,0,3,0,5,10,8,6,0,4,7,2] [] Required := by
  refine priced 10004 [(455,p 0x19312814938d1883122082),(909,p 0xa92940b14830e1882),(909,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step132942 : Forces 13 101 11 [1,0,3,0,5,0,8,6,10,4,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step73512 : Forces 13 101 10 [1,0,3,0,5,0,8,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step132938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132939⟩, True.intro⟩, step132940⟩, True.intro⟩, step132941⟩, True.intro⟩, True.intro⟩, step132942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34399 : Forces 13 101 9 [1,0,3,0,5,0,8,6,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step73512
  decide +kernel

theorem step34400 : Forces 13 101 9 [1,0,3,0,5,0,0,6,8,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step15346 : Forces 13 101 8 [1,0,3,0,5,0,0,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step34395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34396⟩, True.intro⟩, step34397⟩, True.intro⟩, step34398⟩, step34399⟩, True.intro⟩, step34400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7073 : Forces 13 101 7 [1,0,3,0,5,0,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step15340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15341⟩, True.intro⟩, step15342⟩, True.intro⟩, step15343⟩, step15344⟩, True.intro⟩, step15345⟩, True.intro⟩, step15346⟩, True.intro⟩
  decide +kernel

theorem step7074 : Forces 13 101 7 [1,0,3,0,5,0,0,0,6,4,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step15347 : Forces 13 101 8 [1,0,3,0,5,0,0,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step15348 : Forces 13 101 8 [1,7,3,0,5,0,0,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15349 : Forces 13 101 8 [1,0,3,7,5,0,0,0,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step15350 : Forces 13 101 8 [1,0,3,0,5,7,0,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step73513 : Forces 13 101 10 [1,0,3,0,5,0,7,0,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73514 : Forces 13 101 10 [1,9,3,0,5,0,7,0,0,4,6,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step73515 : Forces 13 101 10 [1,0,3,9,5,0,7,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step73516 : Forces 13 101 10 [1,0,3,0,5,9,7,0,0,4,6,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step209241 : Forces 13 101 12 [1,0,3,0,5,0,7,9,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209242 : Forces 13 101 12 [1,11,3,0,5,0,7,9,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step209243 : Forces 13 101 12 [1,0,3,11,5,0,7,9,0,4,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step209244 : Forces 13 101 12 [1,0,3,0,5,11,7,9,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step209245 : Forces 13 101 12 [1,0,3,0,5,0,7,9,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132943 : Forces 13 101 11 [1,0,3,0,5,0,7,9,0,4,6,2] [] Required := by
  refine splitGap ?_ step209241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209242⟩, True.intro⟩, step209243⟩, True.intro⟩, step209244⟩, True.intro⟩, True.intro⟩, step209245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73517 : Forces 13 101 10 [1,0,3,0,5,0,7,9,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step132943
  decide +kernel

theorem step73518 : Forces 13 101 10 [1,0,3,0,5,0,7,0,9,4,6,2] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step34401 : Forces 13 101 9 [1,0,3,0,5,0,7,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step73513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73514⟩, True.intro⟩, step73515⟩, True.intro⟩, step73516⟩, True.intro⟩, step73517⟩, step73518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15351 : Forces 13 101 8 [1,0,3,0,5,0,7,0,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step34401
  decide +kernel

theorem step73519 : Forces 13 101 10 [1,0,3,0,5,0,0,7,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73520 : Forces 13 101 10 [1,9,3,0,5,0,0,7,0,4,6,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step73521 : Forces 13 101 10 [1,0,3,9,5,0,0,7,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step209246 : Forces 13 101 12 [1,0,3,0,5,9,0,7,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step209247 : Forces 13 101 12 [1,11,3,0,5,9,0,7,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step209248 : Forces 13 101 12 [1,0,3,11,5,9,0,7,0,4,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step376191 : Forces 13 101 14 [1,0,3,0,5,9,11,7,0,4,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376192 : Forces 13 101 14 [1,13,3,0,5,9,11,7,0,4,6,2] [] Required := by
  refine collision 0 2 4 6 14 ?_
  decide +kernel

theorem step376193 : Forces 13 101 14 [1,0,3,13,5,9,11,7,0,4,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step376194 : Forces 13 101 14 [1,0,3,0,5,9,11,7,13,4,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step301523 : Forces 13 101 13 [1,0,3,0,5,9,11,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step376191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376192⟩, True.intro⟩, step376193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209249 : Forces 13 101 12 [1,0,3,0,5,9,11,7,0,4,6,2] [] Required := by
  refine advance 9 12 ?_ step301523
  decide +kernel

theorem step209250 : Forces 13 101 12 [1,0,3,0,5,9,0,7,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step132944 : Forces 13 101 11 [1,0,3,0,5,9,0,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step209246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209247⟩, True.intro⟩, step209248⟩, True.intro⟩, True.intro⟩, step209249⟩, True.intro⟩, step209250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73522 : Forces 13 101 10 [1,0,3,0,5,9,0,7,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step132944
  decide +kernel

theorem step209251 : Forces 13 101 12 [1,0,3,0,5,0,9,7,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209252 : Forces 13 101 12 [1,11,3,0,5,0,9,7,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step209253 : Forces 13 101 12 [1,0,3,11,5,0,9,7,0,4,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step209254 : Forces 13 101 12 [1,0,3,0,5,11,9,7,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step209255 : Forces 13 101 12 [1,0,3,0,5,0,9,7,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132945 : Forces 13 101 11 [1,0,3,0,5,0,9,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step209251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209252⟩, True.intro⟩, step209253⟩, True.intro⟩, step209254⟩, True.intro⟩, True.intro⟩, step209255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73523 : Forces 13 101 10 [1,0,3,0,5,0,9,7,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step132945
  decide +kernel

theorem step73524 : Forces 13 101 10 [1,0,3,0,5,0,0,7,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step34402 : Forces 13 101 9 [1,0,3,0,5,0,0,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step73519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73520⟩, True.intro⟩, step73521⟩, True.intro⟩, step73522⟩, step73523⟩, True.intro⟩, step73524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15352 : Forces 13 101 8 [1,0,3,0,5,0,0,7,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step34402
  decide +kernel

theorem step15353 : Forces 13 101 8 [1,0,3,0,5,0,0,0,7,4,6,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step7075 : Forces 13 101 7 [1,0,3,0,5,0,0,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step15347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15348⟩, True.intro⟩, step15349⟩, True.intro⟩, step15350⟩, step15351⟩, step15352⟩, step15353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2845 : Forces 13 101 6 [1,0,3,0,5,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7069⟩, True.intro⟩, step7070⟩, True.intro⟩, step7071⟩, step7072⟩, step7073⟩, step7074⟩, True.intro⟩, step7075⟩, True.intro⟩
  decide +kernel

end Pure13L101
