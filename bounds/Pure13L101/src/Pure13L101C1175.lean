import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7483 : Forces 13 101 7 [1,0,5,0,3,0,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f1483162882),(1,p 0x19316a329a688e628d1083122082),(1,p 0x64c5a89a689e318a14840e1882)] ?_
  decide +kernel

theorem step36321 : Forces 13 101 9 [1,6,5,0,3,0,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step36322 : Forces 13 101 9 [1,6,5,8,3,0,0,0,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step36323 : Forces 13 101 9 [1,6,5,0,3,8,0,0,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step76875 : Forces 13 101 10 [1,6,5,0,3,0,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76876 : Forces 13 101 10 [1,6,5,9,3,0,8,0,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76877 : Forces 13 101 10 [1,6,5,0,3,9,8,0,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136961 : Forces 13 101 11 [1,6,5,0,3,0,8,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136962 : Forces 13 101 11 [1,6,5,10,3,0,8,9,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step136963 : Forces 13 101 11 [1,6,5,0,3,10,8,9,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c94940a49c68c41852082902),(1429,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step136964 : Forces 13 101 11 [1,6,5,0,3,0,8,9,10,4,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136965 : Forces 13 101 11 [1,6,5,0,3,0,8,9,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76878 : Forces 13 101 10 [1,6,5,0,3,0,8,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step136961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136962⟩, True.intro⟩, step136963⟩, True.intro⟩, True.intro⟩, step136964⟩, True.intro⟩, step136965⟩, True.intro⟩
  decide +kernel

theorem step76879 : Forces 13 101 10 [1,6,5,0,3,0,8,0,9,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d431692a520e44831468a41852082902),(417,p 0x3262d431692a4a0e3c731458a41842082102),(1250,p 0x62d621081a318a)] ?_
  decide +kernel

theorem step76880 : Forces 13 101 10 [1,6,5,0,3,0,8,0,0,4,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36324 : Forces 13 101 9 [1,6,5,0,3,0,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76876⟩, True.intro⟩, step76877⟩, True.intro⟩, step76878⟩, step76879⟩, True.intro⟩, step76880⟩, True.intro⟩
  decide +kernel

theorem step76881 : Forces 13 101 10 [1,6,5,0,3,0,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76882 : Forces 13 101 10 [1,6,5,9,3,0,0,8,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76883 : Forces 13 101 10 [1,6,5,0,3,9,0,8,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136966 : Forces 13 101 11 [1,6,5,0,3,0,9,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136967 : Forces 13 101 11 [1,6,5,10,3,0,9,8,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step136968 : Forces 13 101 11 [1,6,5,0,3,10,9,8,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c94940a49c68c41852082902),(1429,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step136969 : Forces 13 101 11 [1,6,5,0,3,0,9,8,10,4,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136970 : Forces 13 101 11 [1,6,5,0,3,0,9,8,0,4,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76884 : Forces 13 101 10 [1,6,5,0,3,0,9,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step136966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136967⟩, True.intro⟩, step136968⟩, True.intro⟩, True.intro⟩, step136969⟩, True.intro⟩, step136970⟩, True.intro⟩
  decide +kernel

theorem step76885 : Forces 13 101 10 [1,6,5,0,3,0,0,8,9,4,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step76886 : Forces 13 101 10 [1,6,5,0,3,0,0,8,0,4,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36325 : Forces 13 101 9 [1,6,5,0,3,0,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step76881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76882⟩, True.intro⟩, step76883⟩, step76884⟩, True.intro⟩, step76885⟩, True.intro⟩, step76886⟩, True.intro⟩
  decide +kernel

theorem step36326 : Forces 13 101 9 [1,6,5,0,3,0,0,0,8,4,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step36327 : Forces 13 101 9 [1,6,5,0,3,0,0,0,0,4,8,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step16266 : Forces 13 101 8 [1,6,5,0,3,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step36321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36322⟩, True.intro⟩, step36323⟩, step36324⟩, step36325⟩, step36326⟩, True.intro⟩, step36327⟩, True.intro⟩
  decide +kernel

theorem step7484 : Forces 13 101 7 [1,6,5,0,3,0,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16266
  decide +kernel

theorem step7485 : Forces 13 101 7 [1,0,5,6,3,0,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a6418a1cc4162882),(1,p 0x64c5a8ca69a2398a18c4122082),(1,p 0x3262d44d344f18c50e1882)] ?_
  decide +kernel

theorem step16267 : Forces 13 101 8 [1,0,5,0,3,6,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step16268 : Forces 13 101 8 [1,7,5,0,3,6,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(645,p 0x64c5a8cb2a92730939478c41862083102),(161,p 0x64c5a8caa890730839468c41852082902),(646,p 0x19316a2a89e39cc),(645,p 0x316b2239ce)] ?_
  decide +kernel

theorem step16269 : Forces 13 101 8 [1,0,5,7,3,6,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step16270 : Forces 13 101 8 [1,0,5,0,3,6,7,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step36328 : Forces 13 101 9 [1,0,5,0,3,6,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36329 : Forces 13 101 9 [1,8,5,0,3,6,0,7,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36330 : Forces 13 101 9 [1,0,5,8,3,6,0,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36331 : Forces 13 101 9 [1,0,5,0,3,6,8,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36332 : Forces 13 101 9 [1,0,5,0,3,6,0,7,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36333 : Forces 13 101 9 [1,0,5,0,3,6,0,7,0,4,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98941524e610728d1883162882),(1,p 0xc98941320e610728d1883162882),(4,p 0xb94941120e610728d14830e1882),(4,p 0xa1082)] ?_
  decide +kernel

theorem step16271 : Forces 13 101 8 [1,0,5,0,3,6,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step36328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36329⟩, True.intro⟩, step36330⟩, True.intro⟩, True.intro⟩, step36331⟩, True.intro⟩, step36332⟩, True.intro⟩, step36333⟩, True.intro⟩
  decide +kernel

theorem step16272 : Forces 13 101 8 [1,0,5,0,3,6,0,0,7,4,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16273 : Forces 13 101 8 [1,0,5,0,3,6,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7486 : Forces 13 101 7 [1,0,5,0,3,6,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16268⟩, True.intro⟩, step16269⟩, True.intro⟩, True.intro⟩, step16270⟩, step16271⟩, step16272⟩, True.intro⟩, step16273⟩, True.intro⟩
  decide +kernel

theorem step16274 : Forces 13 101 8 [1,0,5,0,3,0,6,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76887 : Forces 13 101 10 [1,7,5,0,3,0,6,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76888 : Forces 13 101 10 [1,7,5,9,3,0,6,0,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76889 : Forces 13 101 10 [1,7,5,0,3,9,6,0,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step136971 : Forces 13 101 11 [1,7,5,0,3,0,6,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136972 : Forces 13 101 11 [1,7,5,10,3,0,6,9,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step136973 : Forces 13 101 11 [1,7,5,0,3,10,6,9,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136974 : Forces 13 101 11 [1,7,5,0,3,0,6,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136975 : Forces 13 101 11 [1,7,5,0,3,0,6,9,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76890 : Forces 13 101 10 [1,7,5,0,3,0,6,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step136971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136972⟩, True.intro⟩, step136973⟩, True.intro⟩, True.intro⟩, step136974⟩, True.intro⟩, step136975⟩, True.intro⟩
  decide +kernel

theorem step76891 : Forces 13 101 10 [1,7,5,0,3,0,6,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step76892 : Forces 13 101 10 [1,7,5,0,3,0,6,0,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step36334 : Forces 13 101 9 [1,7,5,0,3,0,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76888⟩, True.intro⟩, step76889⟩, True.intro⟩, step76890⟩, step76891⟩, True.intro⟩, step76892⟩, True.intro⟩
  decide +kernel

theorem step16275 : Forces 13 101 8 [1,7,5,0,3,0,6,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36334
  decide +kernel

theorem step16276 : Forces 13 101 8 [1,0,5,7,3,0,6,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step16277 : Forces 13 101 8 [1,0,5,0,3,7,6,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step36335 : Forces 13 101 9 [1,0,5,0,3,0,6,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step36336 : Forces 13 101 9 [1,8,5,0,3,0,6,7,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step36337 : Forces 13 101 9 [1,0,5,8,3,0,6,7,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step36338 : Forces 13 101 9 [1,0,5,0,3,8,6,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36339 : Forces 13 101 9 [1,0,5,0,3,0,6,7,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76893 : Forces 13 101 10 [1,0,5,0,3,0,6,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76894 : Forces 13 101 10 [1,9,5,0,3,0,6,7,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76895 : Forces 13 101 10 [1,0,5,9,3,0,6,7,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step76896 : Forces 13 101 10 [1,0,5,0,3,9,6,7,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step76897 : Forces 13 101 10 [1,0,5,0,3,0,6,7,9,4,8,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step36340 : Forces 13 101 9 [1,0,5,0,3,0,6,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step76893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76894⟩, True.intro⟩, step76895⟩, True.intro⟩, step76896⟩, True.intro⟩, True.intro⟩, step76897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16278 : Forces 13 101 8 [1,0,5,0,3,0,6,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step36335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36336⟩, True.intro⟩, step36337⟩, True.intro⟩, step36338⟩, True.intro⟩, True.intro⟩, step36339⟩, True.intro⟩, step36340⟩, True.intro⟩
  decide +kernel

theorem step16279 : Forces 13 101 8 [1,0,5,0,3,0,6,0,7,4,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step36341 : Forces 13 101 9 [1,0,5,0,3,0,6,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step36342 : Forces 13 101 9 [1,8,5,0,3,0,6,0,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36343 : Forces 13 101 9 [1,0,5,8,3,0,6,0,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step36344 : Forces 13 101 9 [1,0,5,0,3,8,6,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step136976 : Forces 13 101 11 [1,0,5,0,3,0,6,8,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136977 : Forces 13 101 11 [1,10,5,0,3,0,6,8,0,4,7,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136978 : Forces 13 101 11 [1,0,5,10,3,0,6,8,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136979 : Forces 13 101 11 [1,0,5,0,3,10,6,8,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136980 : Forces 13 101 11 [1,0,5,0,3,0,6,8,10,4,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step76898 : Forces 13 101 10 [1,0,5,0,3,0,6,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step136976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136977⟩, True.intro⟩, step136978⟩, True.intro⟩, step136979⟩, True.intro⟩, True.intro⟩, step136980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36345 : Forces 13 101 9 [1,0,5,0,3,0,6,8,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step76898
  decide +kernel

theorem step36346 : Forces 13 101 9 [1,0,5,0,3,0,6,0,8,4,7,2] [] Required := by
  refine priced 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78c628b14830e1882)] ?_
  decide +kernel

theorem step16280 : Forces 13 101 8 [1,0,5,0,3,0,6,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step36341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36342⟩, True.intro⟩, step36343⟩, True.intro⟩, step36344⟩, True.intro⟩, step36345⟩, step36346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7487 : Forces 13 101 7 [1,0,5,0,3,0,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16275⟩, True.intro⟩, step16276⟩, True.intro⟩, step16277⟩, True.intro⟩, step16278⟩, step16279⟩, True.intro⟩, step16280⟩, True.intro⟩
  decide +kernel

theorem step16281 : Forces 13 101 8 [1,0,5,0,3,0,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76899 : Forces 13 101 10 [1,7,5,0,3,0,0,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76900 : Forces 13 101 10 [1,7,5,9,3,0,0,6,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76901 : Forces 13 101 10 [1,7,5,0,3,9,0,6,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step136981 : Forces 13 101 11 [1,7,5,0,3,0,9,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136982 : Forces 13 101 11 [1,7,5,10,3,0,9,6,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step136983 : Forces 13 101 11 [1,7,5,0,3,10,9,6,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136984 : Forces 13 101 11 [1,7,5,0,3,0,9,6,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136985 : Forces 13 101 11 [1,7,5,0,3,0,9,6,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76902 : Forces 13 101 10 [1,7,5,0,3,0,9,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step136981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136982⟩, True.intro⟩, step136983⟩, True.intro⟩, True.intro⟩, step136984⟩, True.intro⟩, step136985⟩, True.intro⟩
  decide +kernel

theorem step76903 : Forces 13 101 10 [1,7,5,0,3,0,0,6,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step76904 : Forces 13 101 10 [1,7,5,0,3,0,0,6,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step36347 : Forces 13 101 9 [1,7,5,0,3,0,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step76899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76900⟩, True.intro⟩, step76901⟩, step76902⟩, True.intro⟩, step76903⟩, True.intro⟩, step76904⟩, True.intro⟩
  decide +kernel

theorem step16282 : Forces 13 101 8 [1,7,5,0,3,0,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36347
  decide +kernel

theorem step16283 : Forces 13 101 8 [1,0,5,7,3,0,0,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step36348 : Forces 13 101 9 [1,0,5,0,3,7,0,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step213631 : Forces 13 101 12 [1,8,5,0,3,7,0,6,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213632 : Forces 13 101 12 [1,8,5,11,3,7,0,6,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213633 : Forces 13 101 12 [1,8,5,0,3,7,11,6,0,4,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213634 : Forces 13 101 12 [1,8,5,0,3,7,0,6,11,4,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce),(384,p 0x62d6)] ?_
  decide +kernel

theorem step213635 : Forces 13 101 12 [1,8,5,0,3,7,0,6,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step136986 : Forces 13 101 11 [1,8,5,0,3,7,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step213631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213632⟩, True.intro⟩, True.intro⟩, step213633⟩, True.intro⟩, step213634⟩, True.intro⟩, step213635⟩, True.intro⟩
  decide +kernel

theorem step76905 : Forces 13 101 10 [1,8,5,0,3,7,0,6,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step136986
  decide +kernel

theorem step36349 : Forces 13 101 9 [1,8,5,0,3,7,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step76905
  decide +kernel

theorem step36350 : Forces 13 101 9 [1,0,5,8,3,7,0,6,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36351 : Forces 13 101 9 [1,0,5,0,3,7,8,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36352 : Forces 13 101 9 [1,0,5,0,3,7,0,6,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36353 : Forces 13 101 9 [1,0,5,0,3,7,0,6,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16284 : Forces 13 101 8 [1,0,5,0,3,7,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step36348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36349⟩, True.intro⟩, step36350⟩, True.intro⟩, True.intro⟩, step36351⟩, True.intro⟩, step36352⟩, True.intro⟩, step36353⟩, True.intro⟩
  decide +kernel

theorem step36354 : Forces 13 101 9 [1,0,5,0,3,0,7,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step36355 : Forces 13 101 9 [1,8,5,0,3,0,7,6,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step36356 : Forces 13 101 9 [1,0,5,8,3,0,7,6,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step36357 : Forces 13 101 9 [1,0,5,0,3,8,7,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36358 : Forces 13 101 9 [1,0,5,0,3,0,7,6,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76906 : Forces 13 101 10 [1,0,5,0,3,0,7,6,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76907 : Forces 13 101 10 [1,9,5,0,3,0,7,6,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76908 : Forces 13 101 10 [1,0,5,9,3,0,7,6,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step76909 : Forces 13 101 10 [1,0,5,0,3,9,7,6,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step76910 : Forces 13 101 10 [1,0,5,0,3,0,7,6,9,4,8,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step36359 : Forces 13 101 9 [1,0,5,0,3,0,7,6,0,4,8,2] [] Required := by
  refine splitGap ?_ step76906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76907⟩, True.intro⟩, step76908⟩, True.intro⟩, step76909⟩, True.intro⟩, True.intro⟩, step76910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16285 : Forces 13 101 8 [1,0,5,0,3,0,7,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step36354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36355⟩, True.intro⟩, step36356⟩, True.intro⟩, step36357⟩, True.intro⟩, True.intro⟩, step36358⟩, True.intro⟩, step36359⟩, True.intro⟩
  decide +kernel

theorem step16286 : Forces 13 101 8 [1,0,5,0,3,0,0,6,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step36360 : Forces 13 101 9 [1,0,5,0,3,0,0,6,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step36361 : Forces 13 101 9 [1,8,5,0,3,0,0,6,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36362 : Forces 13 101 9 [1,0,5,8,3,0,0,6,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step36363 : Forces 13 101 9 [1,0,5,0,3,8,0,6,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step136987 : Forces 13 101 11 [1,0,5,0,3,0,8,6,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136988 : Forces 13 101 11 [1,10,5,0,3,0,8,6,0,4,7,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136989 : Forces 13 101 11 [1,0,5,10,3,0,8,6,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136990 : Forces 13 101 11 [1,0,5,0,3,10,8,6,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136991 : Forces 13 101 11 [1,0,5,0,3,0,8,6,10,4,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step76911 : Forces 13 101 10 [1,0,5,0,3,0,8,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step136987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136988⟩, True.intro⟩, step136989⟩, True.intro⟩, step136990⟩, True.intro⟩, True.intro⟩, step136991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36364 : Forces 13 101 9 [1,0,5,0,3,0,8,6,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step76911
  decide +kernel

theorem step36365 : Forces 13 101 9 [1,0,5,0,3,0,0,6,8,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step16287 : Forces 13 101 8 [1,0,5,0,3,0,0,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step36360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36361⟩, True.intro⟩, step36362⟩, True.intro⟩, step36363⟩, step36364⟩, True.intro⟩, step36365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7488 : Forces 13 101 7 [1,0,5,0,3,0,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step16281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16282⟩, True.intro⟩, step16283⟩, True.intro⟩, step16284⟩, step16285⟩, True.intro⟩, step16286⟩, True.intro⟩, step16287⟩, True.intro⟩
  decide +kernel

theorem step7489 : Forces 13 101 7 [1,0,5,0,3,0,0,0,6,4,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step16288 : Forces 13 101 8 [1,0,5,0,3,0,0,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step16289 : Forces 13 101 8 [1,7,5,0,3,0,0,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16290 : Forces 13 101 8 [1,0,5,7,3,0,0,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step16291 : Forces 13 101 8 [1,0,5,0,3,7,0,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step76912 : Forces 13 101 10 [1,0,5,0,3,0,7,0,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76913 : Forces 13 101 10 [1,9,5,0,3,0,7,0,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step76914 : Forces 13 101 10 [1,0,5,9,3,0,7,0,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step76915 : Forces 13 101 10 [1,0,5,0,3,9,7,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step213636 : Forces 13 101 12 [1,0,5,0,3,0,7,9,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step213637 : Forces 13 101 12 [1,11,5,0,3,0,7,9,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step213638 : Forces 13 101 12 [1,0,5,11,3,0,7,9,0,4,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step213639 : Forces 13 101 12 [1,0,5,0,3,11,7,9,0,4,6,2] [] Required := by
  refine priced 20 [(2,p 0x19292812938b14830e1882),(3,p 0x14948b14830e1882)] ?_
  decide +kernel

theorem step213640 : Forces 13 101 12 [1,0,5,0,3,0,7,9,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step136992 : Forces 13 101 11 [1,0,5,0,3,0,7,9,0,4,6,2] [] Required := by
  refine splitGap ?_ step213636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213637⟩, True.intro⟩, step213638⟩, True.intro⟩, step213639⟩, True.intro⟩, True.intro⟩, step213640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76916 : Forces 13 101 10 [1,0,5,0,3,0,7,9,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step136992
  decide +kernel

theorem step76917 : Forces 13 101 10 [1,0,5,0,3,0,7,0,9,4,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36366 : Forces 13 101 9 [1,0,5,0,3,0,7,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step76912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76913⟩, True.intro⟩, step76914⟩, True.intro⟩, step76915⟩, True.intro⟩, step76916⟩, step76917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16292 : Forces 13 101 8 [1,0,5,0,3,0,7,0,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step36366
  decide +kernel

theorem step76918 : Forces 13 101 10 [1,0,5,0,3,0,0,7,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76919 : Forces 13 101 10 [1,9,5,0,3,0,0,7,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step76920 : Forces 13 101 10 [1,0,5,9,3,0,0,7,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step76921 : Forces 13 101 10 [1,0,5,0,3,9,0,7,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step213641 : Forces 13 101 12 [1,0,5,0,3,0,9,7,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step213642 : Forces 13 101 12 [1,11,5,0,3,0,9,7,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step213643 : Forces 13 101 12 [1,0,5,11,3,0,9,7,0,4,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step213644 : Forces 13 101 12 [1,0,5,0,3,11,9,7,0,4,6,2] [] Required := by
  refine priced 10000 [(1111,p 0xc94940d14830e1882),(1111,p 0xa92940b14830e1882),(556,p 0xa1082)] ?_
  decide +kernel

theorem step213645 : Forces 13 101 12 [1,0,5,0,3,0,9,7,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step136993 : Forces 13 101 11 [1,0,5,0,3,0,9,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step213641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213642⟩, True.intro⟩, step213643⟩, True.intro⟩, step213644⟩, True.intro⟩, True.intro⟩, step213645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76922 : Forces 13 101 10 [1,0,5,0,3,0,9,7,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step136993
  decide +kernel

theorem step76923 : Forces 13 101 10 [1,0,5,0,3,0,0,7,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step36367 : Forces 13 101 9 [1,0,5,0,3,0,0,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step76918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76919⟩, True.intro⟩, step76920⟩, True.intro⟩, step76921⟩, step76922⟩, True.intro⟩, step76923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16293 : Forces 13 101 8 [1,0,5,0,3,0,0,7,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step36367
  decide +kernel

theorem step16294 : Forces 13 101 8 [1,0,5,0,3,0,0,0,7,4,6,2] [] Required := by
  refine priced 9999 [(333,p 0xba678e628d1883122082),(334,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(333,p 0x9a278e628b14830e1882),(167,p 0x2689e318a14840e1882),(333,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step7490 : Forces 13 101 7 [1,0,5,0,3,0,0,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step16288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16289⟩, True.intro⟩, step16290⟩, True.intro⟩, step16291⟩, step16292⟩, step16293⟩, step16294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2963 : Forces 13 101 6 [1,0,5,0,3,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7484⟩, True.intro⟩, step7485⟩, True.intro⟩, step7486⟩, step7487⟩, step7488⟩, step7489⟩, True.intro⟩, step7490⟩, True.intro⟩
  decide +kernel

theorem step2964 : Forces 13 101 6 [1,0,0,5,3,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(190,p 0x19316a32caa89062883106962882),(497,p 0x19316a32caa89062883105962882),(190,p 0x19316a32aa289062883105962882),(213,p 0x19316a32aa278e62873105962882),(24,p 0x64c5a8aa289a318a18c40a1082),(189,p 0x64c5a8aa279a318a18c40a1082),(24,p 0x3262d44d11ce70a1082),(261,p 0x64c5a84a521ce70a1082),(23,p 0x3262d41ce70a1082)] ?_
  decide +kernel

end Pure13L101
