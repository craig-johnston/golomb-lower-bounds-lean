import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7409 : Forces 13 101 7 [1,0,5,0,3,0,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step36067 : Forces 13 101 9 [1,6,5,0,3,0,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step36068 : Forces 13 101 9 [1,6,5,8,3,0,0,4,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step36069 : Forces 13 101 9 [1,6,5,0,3,8,0,4,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step36070 : Forces 13 101 9 [1,6,5,0,3,0,8,4,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step36071 : Forces 13 101 9 [1,6,5,0,3,0,0,4,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step76489 : Forces 13 101 10 [1,6,5,0,3,0,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76490 : Forces 13 101 10 [1,6,5,9,3,0,0,4,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76491 : Forces 13 101 10 [1,6,5,0,3,9,0,4,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136603 : Forces 13 101 11 [1,6,5,0,3,0,9,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136604 : Forces 13 101 11 [1,6,5,10,3,0,9,4,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step136605 : Forces 13 101 11 [1,6,5,0,3,10,9,4,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step136606 : Forces 13 101 11 [1,6,5,0,3,0,9,4,10,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136607 : Forces 13 101 11 [1,6,5,0,3,0,9,4,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76492 : Forces 13 101 10 [1,6,5,0,3,0,9,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step136603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136604⟩, True.intro⟩, step136605⟩, True.intro⟩, True.intro⟩, step136606⟩, True.intro⟩, step136607⟩, True.intro⟩
  decide +kernel

theorem step76493 : Forces 13 101 10 [1,6,5,0,3,0,0,4,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step76494 : Forces 13 101 10 [1,6,5,0,3,0,0,4,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36072 : Forces 13 101 9 [1,6,5,0,3,0,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step76489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76490⟩, True.intro⟩, step76491⟩, step76492⟩, True.intro⟩, step76493⟩, True.intro⟩, step76494⟩, True.intro⟩
  decide +kernel

theorem step76495 : Forces 13 101 10 [1,6,5,0,3,0,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step76496 : Forces 13 101 10 [1,6,5,9,3,0,0,4,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76497 : Forces 13 101 10 [1,6,5,0,3,9,0,4,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step76498 : Forces 13 101 10 [1,6,5,0,3,0,9,4,0,0,8,2] [] Required := by
  refine priced 10000 [(1111,p 0x1954a4a04a4e44831468a41852082902),(2222,p 0x5494a4318c),(2223,p 0x2a4a52)] ?_
  decide +kernel

theorem step76499 : Forces 13 101 10 [1,6,5,0,3,0,0,4,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step76500 : Forces 13 101 10 [1,6,5,0,3,0,0,4,0,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step36073 : Forces 13 101 9 [1,6,5,0,3,0,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step76495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76496⟩, True.intro⟩, step76497⟩, step76498⟩, True.intro⟩, step76499⟩, step76500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16126 : Forces 13 101 8 [1,6,5,0,3,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step36067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36068⟩, True.intro⟩, step36069⟩, step36070⟩, True.intro⟩, step36071⟩, step36072⟩, step36073⟩, True.intro⟩
  decide +kernel

theorem step7410 : Forces 13 101 7 [1,6,5,0,3,0,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16126
  decide +kernel

theorem step7411 : Forces 13 101 7 [1,0,5,6,3,0,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step16127 : Forces 13 101 8 [1,0,5,0,3,6,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step16128 : Forces 13 101 8 [1,7,5,0,3,6,0,4,0,0,0,2] [] Required := by
  refine priced 40 [(2,p 0x65964c4a0a92730939488e41862083102),(1,p 0x65964c4a0a92730939468c41852082902),(2,p 0x6554c94a041ce),(6,p 0x325294)] ?_
  decide +kernel

theorem step16129 : Forces 13 101 8 [1,0,5,7,3,6,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step16130 : Forces 13 101 8 [1,0,5,0,3,6,7,4,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16131 : Forces 13 101 8 [1,0,5,0,3,6,0,4,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step36074 : Forces 13 101 9 [1,0,5,0,3,6,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36075 : Forces 13 101 9 [1,8,5,0,3,6,0,4,0,7,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36076 : Forces 13 101 9 [1,0,5,8,3,6,0,4,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36077 : Forces 13 101 9 [1,0,5,0,3,6,8,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36078 : Forces 13 101 9 [1,0,5,0,3,6,0,4,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36079 : Forces 13 101 9 [1,0,5,0,3,6,0,4,0,7,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98941524e610728d1883162882),(1,p 0xc98941320e610728d1883162882),(4,p 0xb94941120e610728d14830e1882),(4,p 0xa1082)] ?_
  decide +kernel

theorem step16132 : Forces 13 101 8 [1,0,5,0,3,6,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step36074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36075⟩, True.intro⟩, step36076⟩, True.intro⟩, True.intro⟩, step36077⟩, True.intro⟩, step36078⟩, True.intro⟩, step36079⟩, True.intro⟩
  decide +kernel

theorem step16133 : Forces 13 101 8 [1,0,5,0,3,6,0,4,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7412 : Forces 13 101 7 [1,0,5,0,3,6,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step16127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16128⟩, True.intro⟩, step16129⟩, True.intro⟩, True.intro⟩, step16130⟩, True.intro⟩, step16131⟩, step16132⟩, step16133⟩, True.intro⟩
  decide +kernel

theorem step16134 : Forces 13 101 8 [1,0,5,0,3,0,6,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step16135 : Forces 13 101 8 [1,7,5,0,3,0,6,4,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65964a4a0524e44831468a41852082902),(357,p 0x65954a4a04a4e44831458a41852082902),(179,p 0x19655252812939120c5162906),(1786,p 0x195494a4318c)] ?_
  decide +kernel

theorem step16136 : Forces 13 101 8 [1,0,5,7,3,0,6,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 10 ?_
  decide +kernel

theorem step16137 : Forces 13 101 8 [1,0,5,0,3,7,6,4,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step16138 : Forces 13 101 8 [1,0,5,0,3,0,6,4,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step36080 : Forces 13 101 9 [1,0,5,0,3,0,6,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step36081 : Forces 13 101 9 [1,8,5,0,3,0,6,4,0,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e44831468a41852082902),(769,p 0xc98b515292812939120c5162906),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step36082 : Forces 13 101 9 [1,0,5,8,3,0,6,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step36083 : Forces 13 101 9 [1,0,5,0,3,8,6,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36084 : Forces 13 101 9 [1,0,5,0,3,0,6,4,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step36085 : Forces 13 101 9 [1,0,5,0,3,0,6,4,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16139 : Forces 13 101 8 [1,0,5,0,3,0,6,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step36080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36081⟩, True.intro⟩, step36082⟩, True.intro⟩, step36083⟩, True.intro⟩, True.intro⟩, step36084⟩, True.intro⟩, step36085⟩, True.intro⟩
  decide +kernel

theorem step36086 : Forces 13 101 9 [1,0,5,0,3,0,6,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step36087 : Forces 13 101 9 [1,8,5,0,3,0,6,4,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36088 : Forces 13 101 9 [1,0,5,8,3,0,6,4,0,0,7,2] [] Required := by
  refine priced 21 [(1,p 0x1964c4a05a4e44831441881cc3162882),(1,p 0x1964c4a0524e448314418818c3162882)] ?_
  decide +kernel

theorem step36089 : Forces 13 101 9 [1,0,5,0,3,8,6,4,0,0,7,2] [] Required := by
  refine priced 10001 [(317,p 0x1964a4a04a4e252612928f1c83162882),(993,p 0x659252812938d14830e1882),(39,p 0xc94948b10830e1882),(556,p 0x324a5214840e1882),(555,p 0x25290a1082)] ?_
  decide +kernel

theorem step36090 : Forces 13 101 9 [1,0,5,0,3,0,6,4,8,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a40c51c99262911c83162882),(277,p 0x19314918a40c51c992628f1483122082),(1945,p 0xa1082)] ?_
  decide +kernel

theorem step213362 : Forces 13 101 12 [1,0,5,0,3,0,6,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step213363 : Forces 13 101 12 [1,11,5,0,3,0,6,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213364 : Forces 13 101 12 [1,0,5,11,3,0,6,4,0,8,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831441881cc3162882),(834,p 0x18c60a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step213365 : Forces 13 101 12 [1,0,5,0,3,11,6,4,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step213366 : Forces 13 101 12 [1,0,5,0,3,0,6,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136608 : Forces 13 101 11 [1,0,5,0,3,0,6,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step213362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213363⟩, True.intro⟩, step213364⟩, True.intro⟩, step213365⟩, True.intro⟩, True.intro⟩, step213366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76501 : Forces 13 101 10 [1,0,5,0,3,0,6,4,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step136608
  decide +kernel

theorem step36091 : Forces 13 101 9 [1,0,5,0,3,0,6,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step76501
  decide +kernel

theorem step16140 : Forces 13 101 8 [1,0,5,0,3,0,6,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step36086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36087⟩, True.intro⟩, step36088⟩, True.intro⟩, step36089⟩, True.intro⟩, True.intro⟩, step36090⟩, step36091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7413 : Forces 13 101 7 [1,0,5,0,3,0,6,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step16134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16135⟩, True.intro⟩, step16136⟩, True.intro⟩, step16137⟩, True.intro⟩, True.intro⟩, step16138⟩, step16139⟩, step16140⟩, True.intro⟩
  decide +kernel

theorem step7414 : Forces 13 101 7 [1,0,5,0,3,0,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step16141 : Forces 13 101 8 [1,0,5,0,3,0,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76502 : Forces 13 101 10 [1,7,5,0,3,0,0,4,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76503 : Forces 13 101 10 [1,7,5,9,3,0,0,4,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76504 : Forces 13 101 10 [1,7,5,0,3,9,0,4,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step76505 : Forces 13 101 10 [1,7,5,0,3,0,9,4,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step76506 : Forces 13 101 10 [1,7,5,0,3,0,0,4,9,6,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step76507 : Forces 13 101 10 [1,7,5,0,3,0,0,4,0,6,9,2] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(834,p 0x99294113463142108),(833,p 0x113463142108)] ?_
  decide +kernel

theorem step36092 : Forces 13 101 9 [1,7,5,0,3,0,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step76502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76503⟩, True.intro⟩, step76504⟩, step76505⟩, True.intro⟩, step76506⟩, True.intro⟩, step76507⟩, True.intro⟩
  decide +kernel

theorem step16142 : Forces 13 101 8 [1,7,5,0,3,0,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step36092
  decide +kernel

theorem step16143 : Forces 13 101 8 [1,0,5,7,3,0,0,4,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step36093 : Forces 13 101 9 [1,0,5,0,3,7,0,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step213367 : Forces 13 101 12 [1,8,5,0,3,7,0,4,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213368 : Forces 13 101 12 [1,8,5,11,3,7,0,4,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213369 : Forces 13 101 12 [1,8,5,0,3,7,11,4,0,6,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213370 : Forces 13 101 12 [1,8,5,0,3,7,0,4,11,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce),(384,p 0x62d6)] ?_
  decide +kernel

theorem step213371 : Forces 13 101 12 [1,8,5,0,3,7,0,4,0,6,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step136609 : Forces 13 101 11 [1,8,5,0,3,7,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step213367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213368⟩, True.intro⟩, True.intro⟩, step213369⟩, True.intro⟩, step213370⟩, True.intro⟩, step213371⟩, True.intro⟩
  decide +kernel

theorem step76508 : Forces 13 101 10 [1,8,5,0,3,7,0,4,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step136609
  decide +kernel

theorem step36094 : Forces 13 101 9 [1,8,5,0,3,7,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step76508
  decide +kernel

theorem step36095 : Forces 13 101 9 [1,0,5,8,3,7,0,4,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36096 : Forces 13 101 9 [1,0,5,0,3,7,8,4,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36097 : Forces 13 101 9 [1,0,5,0,3,7,0,4,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36098 : Forces 13 101 9 [1,0,5,0,3,7,0,4,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16144 : Forces 13 101 8 [1,0,5,0,3,7,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step36093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36094⟩, True.intro⟩, step36095⟩, True.intro⟩, True.intro⟩, step36096⟩, True.intro⟩, step36097⟩, True.intro⟩, step36098⟩, True.intro⟩
  decide +kernel

theorem step36099 : Forces 13 101 9 [1,0,5,0,3,0,7,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step136610 : Forces 13 101 11 [1,8,5,0,3,0,7,4,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136611 : Forces 13 101 11 [1,8,5,10,3,0,7,4,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136612 : Forces 13 101 11 [1,8,5,0,3,10,7,4,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136613 : Forces 13 101 11 [1,8,5,0,3,0,7,4,10,6,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step438995 : Forces 13 101 16 [1,8,5,0,3,0,7,4,0,6,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438996 : Forces 13 101 16 [1,8,5,15,3,0,7,4,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step438997 : Forces 13 101 16 [1,8,5,0,3,15,7,4,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step438998 : Forces 13 101 16 [1,8,5,0,3,0,7,4,15,6,10,2] [] Required := by
  refine priced 10 [(1,p 0x4c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step419362 : Forces 13 101 15 [1,8,5,0,3,0,7,4,0,6,10,2] [] Required := by
  refine splitGap ?_ step438995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438996⟩, True.intro⟩, step438997⟩, True.intro⟩, True.intro⟩, step438998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378873 : Forces 13 101 14 [1,8,5,0,3,0,7,4,0,6,10,2] [] Required := by
  refine advance 0 3 ?_ step419362
  decide +kernel

theorem step306068 : Forces 13 101 13 [1,8,5,0,3,0,7,4,0,6,10,2] [] Required := by
  refine advance 1 3 ?_ step378873
  decide +kernel

theorem step213372 : Forces 13 101 12 [1,8,5,0,3,0,7,4,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step306068
  decide +kernel

theorem step136614 : Forces 13 101 11 [1,8,5,0,3,0,7,4,0,6,10,2] [] Required := by
  refine advance 6 8 ?_ step213372
  decide +kernel

theorem step76509 : Forces 13 101 10 [1,8,5,0,3,0,7,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step136610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136611⟩, True.intro⟩, step136612⟩, True.intro⟩, True.intro⟩, step136613⟩, True.intro⟩, step136614⟩, True.intro⟩
  decide +kernel

theorem step36100 : Forces 13 101 9 [1,8,5,0,3,0,7,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step76509
  decide +kernel

theorem step36101 : Forces 13 101 9 [1,0,5,8,3,0,7,4,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step36102 : Forces 13 101 9 [1,0,5,0,3,8,7,4,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step36103 : Forces 13 101 9 [1,0,5,0,3,0,7,4,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76510 : Forces 13 101 10 [1,0,5,0,3,0,7,4,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76511 : Forces 13 101 10 [1,9,5,0,3,0,7,4,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76512 : Forces 13 101 10 [1,0,5,9,3,0,7,4,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step76513 : Forces 13 101 10 [1,0,5,0,3,9,7,4,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step76514 : Forces 13 101 10 [1,0,5,0,3,0,7,4,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step36104 : Forces 13 101 9 [1,0,5,0,3,0,7,4,0,6,8,2] [] Required := by
  refine splitGap ?_ step76510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76511⟩, True.intro⟩, step76512⟩, True.intro⟩, step76513⟩, True.intro⟩, True.intro⟩, step76514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16145 : Forces 13 101 8 [1,0,5,0,3,0,7,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step36099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36100⟩, True.intro⟩, step36101⟩, True.intro⟩, step36102⟩, True.intro⟩, True.intro⟩, step36103⟩, True.intro⟩, step36104⟩, True.intro⟩
  decide +kernel

theorem step16146 : Forces 13 101 8 [1,0,5,0,3,0,0,4,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step36105 : Forces 13 101 9 [1,0,5,0,3,0,0,4,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step36106 : Forces 13 101 9 [1,8,5,0,3,0,0,4,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36107 : Forces 13 101 9 [1,0,5,8,3,0,0,4,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step136615 : Forces 13 101 11 [1,0,5,0,3,8,0,4,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136616 : Forces 13 101 11 [1,10,5,0,3,8,0,4,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step136617 : Forces 13 101 11 [1,0,5,10,3,8,0,4,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step136618 : Forces 13 101 11 [1,0,5,0,3,8,10,4,0,6,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136619 : Forces 13 101 11 [1,0,5,0,3,8,0,4,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step76515 : Forces 13 101 10 [1,0,5,0,3,8,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step136615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136616⟩, True.intro⟩, step136617⟩, True.intro⟩, True.intro⟩, step136618⟩, True.intro⟩, step136619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36108 : Forces 13 101 9 [1,0,5,0,3,8,0,4,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step76515
  decide +kernel

theorem step136620 : Forces 13 101 11 [1,0,5,0,3,0,8,4,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136621 : Forces 13 101 11 [1,10,5,0,3,0,8,4,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step136622 : Forces 13 101 11 [1,0,5,10,3,0,8,4,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step136623 : Forces 13 101 11 [1,0,5,0,3,10,8,4,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step136624 : Forces 13 101 11 [1,0,5,0,3,0,8,4,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76516 : Forces 13 101 10 [1,0,5,0,3,0,8,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step136620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136621⟩, True.intro⟩, step136622⟩, True.intro⟩, step136623⟩, True.intro⟩, True.intro⟩, step136624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36109 : Forces 13 101 9 [1,0,5,0,3,0,8,4,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step76516
  decide +kernel

theorem step36110 : Forces 13 101 9 [1,0,5,0,3,0,0,4,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step16147 : Forces 13 101 8 [1,0,5,0,3,0,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step36105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36106⟩, True.intro⟩, step36107⟩, True.intro⟩, step36108⟩, step36109⟩, True.intro⟩, step36110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7415 : Forces 13 101 7 [1,0,5,0,3,0,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step16141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16142⟩, True.intro⟩, step16143⟩, True.intro⟩, step16144⟩, step16145⟩, True.intro⟩, step16146⟩, True.intro⟩, step16147⟩, True.intro⟩
  decide +kernel

theorem step16148 : Forces 13 101 8 [1,0,5,0,3,0,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step16149 : Forces 13 101 8 [1,7,5,0,3,0,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16150 : Forces 13 101 8 [1,0,5,7,3,0,0,4,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c9894194c9314418818c3162882),(227,p 0x32c989417448314418818c3162882),(511,p 0x32c989413448314418818c3162882),(228,p 0x1964c4a09a2418a1cc4162882),(57,p 0x324a5244d18c50a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step76517 : Forces 13 101 10 [1,0,5,0,3,7,0,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step76518 : Forces 13 101 10 [1,9,5,0,3,7,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step76519 : Forces 13 101 10 [1,0,5,9,3,7,0,4,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step76520 : Forces 13 101 10 [1,0,5,0,3,7,9,4,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76521 : Forces 13 101 10 [1,0,5,0,3,7,0,4,9,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step213373 : Forces 13 101 12 [1,0,5,0,3,7,0,4,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step213374 : Forces 13 101 12 [1,11,5,0,3,7,0,4,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213375 : Forces 13 101 12 [1,0,5,11,3,7,0,4,0,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step213376 : Forces 13 101 12 [1,0,5,0,3,7,11,4,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step213377 : Forces 13 101 12 [1,0,5,0,3,7,0,4,11,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136625 : Forces 13 101 11 [1,0,5,0,3,7,0,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step213373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213374⟩, True.intro⟩, step213375⟩, True.intro⟩, True.intro⟩, step213376⟩, True.intro⟩, step213377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76522 : Forces 13 101 10 [1,0,5,0,3,7,0,4,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step136625
  decide +kernel

theorem step36111 : Forces 13 101 9 [1,0,5,0,3,7,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step76517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76518⟩, True.intro⟩, step76519⟩, True.intro⟩, True.intro⟩, step76520⟩, True.intro⟩, step76521⟩, step76522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16151 : Forces 13 101 8 [1,0,5,0,3,7,0,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36111
  decide +kernel

theorem step76523 : Forces 13 101 10 [1,0,5,0,3,0,7,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step306069 : Forces 13 101 13 [1,9,5,0,3,0,7,4,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step306070 : Forces 13 101 13 [1,9,5,12,3,0,7,4,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step306071 : Forces 13 101 13 [1,9,5,0,3,12,7,4,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step306072 : Forces 13 101 13 [1,9,5,0,3,0,7,4,12,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step378874 : Forces 13 101 14 [1,9,5,0,3,0,7,4,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378875 : Forces 13 101 14 [1,9,5,13,3,0,7,4,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step378876 : Forces 13 101 14 [1,9,5,0,3,13,7,4,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step378877 : Forces 13 101 14 [1,9,5,0,3,0,7,4,13,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step306073 : Forces 13 101 13 [1,9,5,0,3,0,7,4,0,12,6,2] [] Required := by
  refine splitGap ?_ step378874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378875⟩, True.intro⟩, step378876⟩, True.intro⟩, True.intro⟩, step378877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213378 : Forces 13 101 12 [1,9,5,0,3,0,7,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step306069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306070⟩, True.intro⟩, step306071⟩, True.intro⟩, True.intro⟩, step306072⟩, step306073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136626 : Forces 13 101 11 [1,9,5,0,3,0,7,4,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step213378
  decide +kernel

theorem step76524 : Forces 13 101 10 [1,9,5,0,3,0,7,4,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136626
  decide +kernel

theorem step76525 : Forces 13 101 10 [1,0,5,9,3,0,7,4,0,0,6,2] [] Required := by
  refine priced 10002 [(370,p 0x1964c4a0624e4c831441881cc3162882),(186,p 0x1964b4a0524e4c831441881cc3162882),(370,p 0x1964b4a0524e448314398818c3162882),(555,p 0x294a0a1082),(741,p 0xa1082)] ?_
  decide +kernel

theorem step76526 : Forces 13 101 10 [1,0,5,0,3,9,7,4,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76527 : Forces 13 101 10 [1,0,5,0,3,0,7,4,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step136627 : Forces 13 101 11 [1,0,5,0,3,0,7,4,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136628 : Forces 13 101 11 [1,10,5,0,3,0,7,4,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step136629 : Forces 13 101 11 [1,0,5,10,3,0,7,4,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step136630 : Forces 13 101 11 [1,0,5,0,3,10,7,4,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step136631 : Forces 13 101 11 [1,0,5,0,3,0,7,4,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76528 : Forces 13 101 10 [1,0,5,0,3,0,7,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step136627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136628⟩, True.intro⟩, step136629⟩, True.intro⟩, step136630⟩, True.intro⟩, True.intro⟩, step136631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36112 : Forces 13 101 9 [1,0,5,0,3,0,7,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step76523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76524⟩, True.intro⟩, step76525⟩, True.intro⟩, step76526⟩, True.intro⟩, True.intro⟩, step76527⟩, step76528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16152 : Forces 13 101 8 [1,0,5,0,3,0,7,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36112
  decide +kernel

theorem step16153 : Forces 13 101 8 [1,0,5,0,3,0,0,4,7,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step76529 : Forces 13 101 10 [1,0,5,0,3,0,0,4,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76530 : Forces 13 101 10 [1,9,5,0,3,0,0,4,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step76531 : Forces 13 101 10 [1,0,5,9,3,0,0,4,0,7,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step136632 : Forces 13 101 11 [1,0,5,0,3,9,0,4,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136633 : Forces 13 101 11 [1,10,5,0,3,9,0,4,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step136634 : Forces 13 101 11 [1,0,5,10,3,9,0,4,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step136635 : Forces 13 101 11 [1,0,5,0,3,9,10,4,0,7,6,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136636 : Forces 13 101 11 [1,0,5,0,3,9,0,4,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step76532 : Forces 13 101 10 [1,0,5,0,3,9,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step136632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136633⟩, True.intro⟩, step136634⟩, True.intro⟩, True.intro⟩, step136635⟩, True.intro⟩, step136636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76533 : Forces 13 101 10 [1,0,5,0,3,0,9,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step76534 : Forces 13 101 10 [1,0,5,0,3,0,0,4,9,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step36113 : Forces 13 101 9 [1,0,5,0,3,0,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step76529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76530⟩, True.intro⟩, step76531⟩, True.intro⟩, step76532⟩, step76533⟩, True.intro⟩, step76534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16154 : Forces 13 101 8 [1,0,5,0,3,0,0,4,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step36113
  decide +kernel

theorem step7416 : Forces 13 101 7 [1,0,5,0,3,0,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step16148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16149⟩, True.intro⟩, step16150⟩, True.intro⟩, step16151⟩, step16152⟩, True.intro⟩, step16153⟩, step16154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2945 : Forces 13 101 6 [1,0,5,0,3,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7410⟩, True.intro⟩, step7411⟩, True.intro⟩, step7412⟩, step7413⟩, True.intro⟩, step7414⟩, step7415⟩, step7416⟩, True.intro⟩
  decide +kernel

theorem step2946 : Forces 13 101 6 [1,0,0,5,3,0,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(323,p 0x1965931282e990628831079a3082),(322,p 0x1965931282a89062883105962882),(323,p 0x1965931282689062873105962882)] ?_
  decide +kernel

theorem step7417 : Forces 13 101 7 [1,0,0,0,3,5,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc20e51e5962882),(1,p 0x1965925282641cc1ce51a4922082),(1,p 0xcb299294111ce61638e1882)] ?_
  decide +kernel

theorem step7418 : Forces 13 101 7 [1,6,0,0,3,5,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(357,p 0xcb2c98941928e614729134618830c2),(357,p 0xcb2c98941524e612729134618830c2),(1429,p 0x64a52818c6),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step7419 : Forces 13 101 7 [1,0,6,0,3,5,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941728e61472911c831a3082),(167,p 0xcb2c98941524e61272911c831a3082),(250,p 0xcb2c98941524e612728d1883162882),(1500,p 0x19294a0a1082),(667,p 0x5ad6)] ?_
  decide +kernel

theorem step7420 : Forces 13 101 7 [1,0,0,6,3,5,0,4,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step7421 : Forces 13 101 7 [1,0,0,0,3,5,6,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25261e5962882),(1,p 0x32cb24a5025271a4922082),(1,p 0x1965325281638e1882)] ?_
  decide +kernel

theorem step7422 : Forces 13 101 7 [1,0,0,0,3,5,0,4,6,0,0,2] [] Required := by
  refine priced 5000 [(357,p 0xcb2629231482a49cc24e51a69a3082),(143,p 0xcb2629231482a49cc24e51a58e1882)] ?_
  decide +kernel

theorem step7423 : Forces 13 101 7 [1,0,0,0,3,5,0,4,0,6,0,2] [] Required := by
  refine priced 10004 [(556,p 0xc98b51931282a49cc24e52269a3082),(555,p 0xc98b51929282241cc20e51a48e1882),(1111,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7424 : Forces 13 101 7 [1,0,0,0,3,5,0,4,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step2947 : Forces 13 101 6 [1,0,0,0,3,5,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7418⟩, step7419⟩, step7420⟩, True.intro⟩, True.intro⟩, step7421⟩, True.intro⟩, step7422⟩, step7423⟩, step7424⟩, True.intro⟩
  decide +kernel

end Pure13L101
