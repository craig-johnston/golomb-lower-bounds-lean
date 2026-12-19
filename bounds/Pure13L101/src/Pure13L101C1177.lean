import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7499 : Forces 13 101 7 [1,0,0,0,3,0,5,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step36369 : Forces 13 101 9 [1,6,0,0,3,0,5,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76931 : Forces 13 101 10 [1,6,8,0,3,0,5,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76932 : Forces 13 101 10 [1,6,8,9,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76933 : Forces 13 101 10 [1,6,8,0,3,9,5,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step76934 : Forces 13 101 10 [1,6,8,0,3,0,5,9,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step137012 : Forces 13 101 11 [1,6,8,0,3,0,5,0,9,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step137013 : Forces 13 101 11 [1,6,8,10,3,0,5,0,9,4,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step137014 : Forces 13 101 11 [1,6,8,0,3,10,5,0,9,4,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step137015 : Forces 13 101 11 [1,6,8,0,3,0,5,10,9,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137016 : Forces 13 101 11 [1,6,8,0,3,0,5,0,9,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step76935 : Forces 13 101 10 [1,6,8,0,3,0,5,0,9,4,0,2] [] Required := by
  refine splitGap ?_ step137012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137013⟩, True.intro⟩, step137014⟩, True.intro⟩, step137015⟩, True.intro⟩, True.intro⟩, step137016⟩, True.intro⟩
  decide +kernel

theorem step76936 : Forces 13 101 10 [1,6,8,0,3,0,5,0,0,4,9,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step36370 : Forces 13 101 9 [1,6,8,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76932⟩, True.intro⟩, step76933⟩, True.intro⟩, step76934⟩, step76935⟩, True.intro⟩, step76936⟩, True.intro⟩
  decide +kernel

theorem step36371 : Forces 13 101 9 [1,6,0,8,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e44831439882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xc98b51321081a318a)] ?_
  decide +kernel

theorem step36372 : Forces 13 101 9 [1,6,0,0,3,8,5,0,0,4,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step76937 : Forces 13 101 10 [1,6,0,0,3,0,5,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step137017 : Forces 13 101 11 [1,6,9,0,3,0,5,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137018 : Forces 13 101 11 [1,6,9,10,3,0,5,8,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step137019 : Forces 13 101 11 [1,6,9,0,3,10,5,8,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step137020 : Forces 13 101 11 [1,6,9,0,3,0,5,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step137021 : Forces 13 101 11 [1,6,9,0,3,0,5,8,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step76938 : Forces 13 101 10 [1,6,9,0,3,0,5,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step137017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137018⟩, True.intro⟩, step137019⟩, True.intro⟩, True.intro⟩, step137020⟩, True.intro⟩, step137021⟩, True.intro⟩
  decide +kernel

theorem step76939 : Forces 13 101 10 [1,6,0,9,3,0,5,8,0,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76940 : Forces 13 101 10 [1,6,0,0,3,9,5,8,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76941 : Forces 13 101 10 [1,6,0,0,3,0,5,8,9,4,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step76942 : Forces 13 101 10 [1,6,0,0,3,0,5,8,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step36373 : Forces 13 101 9 [1,6,0,0,3,0,5,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step76937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76938⟩, step76939⟩, True.intro⟩, step76940⟩, True.intro⟩, True.intro⟩, step76941⟩, True.intro⟩, step76942⟩, True.intro⟩
  decide +kernel

theorem step76943 : Forces 13 101 10 [1,6,0,0,3,0,5,0,8,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76944 : Forces 13 101 10 [1,6,9,0,3,0,5,0,8,4,0,2] [] Required := by
  refine priced 10004 [(66,p 0x3262d4316932620e54a31478e41862083102),(592,p 0x3262d431692a520e44831478a41852082902),(526,p 0xc98b50c5a4a92838f1cc5162906),(527,p 0x3262d42d6926420e3c73142908)] ?_
  decide +kernel

theorem step76945 : Forces 13 101 10 [1,6,0,9,3,0,5,0,8,4,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step76946 : Forces 13 101 10 [1,6,0,0,3,9,5,0,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step76947 : Forces 13 101 10 [1,6,0,0,3,0,5,9,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76948 : Forces 13 101 10 [1,6,0,0,3,0,5,0,8,4,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d2c318818c2)] ?_
  decide +kernel

theorem step36374 : Forces 13 101 9 [1,6,0,0,3,0,5,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step76943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76944⟩, step76945⟩, True.intro⟩, step76946⟩, True.intro⟩, step76947⟩, True.intro⟩, True.intro⟩, step76948⟩, True.intro⟩
  decide +kernel

theorem step76949 : Forces 13 101 10 [1,6,0,0,3,0,5,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76950 : Forces 13 101 10 [1,6,9,0,3,0,5,0,0,4,8,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step76951 : Forces 13 101 10 [1,6,0,9,3,0,5,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step76952 : Forces 13 101 10 [1,6,0,0,3,9,5,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step76953 : Forces 13 101 10 [1,6,0,0,3,0,5,9,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step76954 : Forces 13 101 10 [1,6,0,0,3,0,5,0,9,4,8,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d2c318818c2)] ?_
  decide +kernel

theorem step36375 : Forces 13 101 9 [1,6,0,0,3,0,5,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step76949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76950⟩, step76951⟩, True.intro⟩, step76952⟩, True.intro⟩, step76953⟩, step76954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16310 : Forces 13 101 8 [1,6,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step36369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36370⟩, step36371⟩, True.intro⟩, step36372⟩, True.intro⟩, step36373⟩, step36374⟩, True.intro⟩, step36375⟩, True.intro⟩
  decide +kernel

theorem step7500 : Forces 13 101 7 [1,6,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16310
  decide +kernel

theorem step16311 : Forces 13 101 8 [1,0,6,0,3,0,5,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76955 : Forces 13 101 10 [1,7,6,0,3,0,5,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76956 : Forces 13 101 10 [1,7,6,9,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76957 : Forces 13 101 10 [1,7,6,0,3,9,5,0,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step76958 : Forces 13 101 10 [1,7,6,0,3,0,5,9,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step76959 : Forces 13 101 10 [1,7,6,0,3,0,5,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step76960 : Forces 13 101 10 [1,7,6,0,3,0,5,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step36376 : Forces 13 101 9 [1,7,6,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76956⟩, True.intro⟩, step76957⟩, True.intro⟩, step76958⟩, step76959⟩, True.intro⟩, step76960⟩, True.intro⟩
  decide +kernel

theorem step16312 : Forces 13 101 8 [1,7,6,0,3,0,5,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36376
  decide +kernel

theorem step16313 : Forces 13 101 8 [1,0,6,7,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step16314 : Forces 13 101 8 [1,0,6,0,3,7,5,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step36377 : Forces 13 101 9 [1,0,6,0,3,0,5,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step137022 : Forces 13 101 11 [1,8,6,0,3,0,5,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137023 : Forces 13 101 11 [1,8,6,10,3,0,5,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step137024 : Forces 13 101 11 [1,8,6,0,3,10,5,7,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step137025 : Forces 13 101 11 [1,8,6,0,3,0,5,7,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step137026 : Forces 13 101 11 [1,8,6,0,3,0,5,7,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step76961 : Forces 13 101 10 [1,8,6,0,3,0,5,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step137022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137023⟩, True.intro⟩, step137024⟩, True.intro⟩, True.intro⟩, step137025⟩, True.intro⟩, step137026⟩, True.intro⟩
  decide +kernel

theorem step36378 : Forces 13 101 9 [1,8,6,0,3,0,5,7,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step76961
  decide +kernel

theorem step36379 : Forces 13 101 9 [1,0,6,8,3,0,5,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step36380 : Forces 13 101 9 [1,0,6,0,3,8,5,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36381 : Forces 13 101 9 [1,0,6,0,3,0,5,7,8,4,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step36382 : Forces 13 101 9 [1,0,6,0,3,0,5,7,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step16315 : Forces 13 101 8 [1,0,6,0,3,0,5,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step36377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36378⟩, True.intro⟩, step36379⟩, True.intro⟩, step36380⟩, True.intro⟩, True.intro⟩, step36381⟩, True.intro⟩, step36382⟩, True.intro⟩
  decide +kernel

theorem step16316 : Forces 13 101 8 [1,0,6,0,3,0,5,0,7,4,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step36383 : Forces 13 101 9 [1,0,6,0,3,0,5,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step36384 : Forces 13 101 9 [1,8,6,0,3,0,5,0,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36385 : Forces 13 101 9 [1,0,6,8,3,0,5,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36386 : Forces 13 101 9 [1,0,6,0,3,8,5,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step36387 : Forces 13 101 9 [1,0,6,0,3,0,5,8,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step36388 : Forces 13 101 9 [1,0,6,0,3,0,5,0,8,4,7,2] [] Required := by
  refine priced 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78c628b14830e1882)] ?_
  decide +kernel

theorem step16317 : Forces 13 101 8 [1,0,6,0,3,0,5,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step36383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36384⟩, True.intro⟩, step36385⟩, True.intro⟩, step36386⟩, True.intro⟩, step36387⟩, step36388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7501 : Forces 13 101 7 [1,0,6,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16312⟩, True.intro⟩, step16313⟩, True.intro⟩, step16314⟩, True.intro⟩, step16315⟩, step16316⟩, True.intro⟩, step16317⟩, True.intro⟩
  decide +kernel

theorem step7502 : Forces 13 101 7 [1,0,0,6,3,0,5,0,0,4,0,2] [] Required := by
  refine priced 10002 [(134,p 0xc98b51964b41c89062883106962882),(150,p 0xc98b51964b41c89062883105962882),(134,p 0xc98b51954a41c89062873105962882),(492,p 0xc98b51954a41c88e62873105962882),(135,p 0xc98b51954941c88e62873105962882),(462,p 0x64c5a8aa2420e3c731438a1082),(344,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step7503 : Forces 13 101 7 [1,0,0,0,3,6,5,0,0,4,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step16318 : Forces 13 101 8 [1,0,0,0,3,0,5,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step76962 : Forces 13 101 10 [1,7,0,0,3,0,5,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step137027 : Forces 13 101 11 [1,7,9,0,3,0,5,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137028 : Forces 13 101 11 [1,7,9,10,3,0,5,6,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step137029 : Forces 13 101 11 [1,7,9,0,3,10,5,6,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x19316a326250312714930a49488e41872083902),(149,p 0x19316a326250312714930a49488e41862083102),(75,p 0x19316a326250292714930a49488e41862083102),(1791,p 0x3262d45494a03108)] ?_
  decide +kernel

theorem step137030 : Forces 13 101 11 [1,7,9,0,3,0,5,6,10,4,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step137031 : Forces 13 101 11 [1,7,9,0,3,0,5,6,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step76963 : Forces 13 101 10 [1,7,9,0,3,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step137027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137028⟩, True.intro⟩, step137029⟩, True.intro⟩, True.intro⟩, step137030⟩, True.intro⟩, step137031⟩, True.intro⟩
  decide +kernel

theorem step76964 : Forces 13 101 10 [1,7,0,9,3,0,5,6,0,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76965 : Forces 13 101 10 [1,7,0,0,3,9,5,6,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76966 : Forces 13 101 10 [1,7,0,0,3,0,5,6,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76967 : Forces 13 101 10 [1,7,0,0,3,0,5,6,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step36389 : Forces 13 101 9 [1,7,0,0,3,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step76962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76963⟩, step76964⟩, True.intro⟩, step76965⟩, True.intro⟩, True.intro⟩, step76966⟩, True.intro⟩, step76967⟩, True.intro⟩
  decide +kernel

theorem step16319 : Forces 13 101 8 [1,7,0,0,3,0,5,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36389
  decide +kernel

theorem step36390 : Forces 13 101 9 [1,0,7,0,3,0,5,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step137032 : Forces 13 101 11 [1,8,7,0,3,0,5,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137033 : Forces 13 101 11 [1,8,7,10,3,0,5,6,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step137034 : Forces 13 101 11 [1,8,7,0,3,10,5,6,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step137035 : Forces 13 101 11 [1,8,7,0,3,0,5,6,10,4,0,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step137036 : Forces 13 101 11 [1,8,7,0,3,0,5,6,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step76968 : Forces 13 101 10 [1,8,7,0,3,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step137032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137033⟩, True.intro⟩, step137034⟩, True.intro⟩, True.intro⟩, step137035⟩, True.intro⟩, step137036⟩, True.intro⟩
  decide +kernel

theorem step36391 : Forces 13 101 9 [1,8,7,0,3,0,5,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step76968
  decide +kernel

theorem step36392 : Forces 13 101 9 [1,0,7,8,3,0,5,6,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step36393 : Forces 13 101 9 [1,0,7,0,3,8,5,6,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step36394 : Forces 13 101 9 [1,0,7,0,3,0,5,6,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76969 : Forces 13 101 10 [1,0,7,0,3,0,5,6,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76970 : Forces 13 101 10 [1,9,7,0,3,0,5,6,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76971 : Forces 13 101 10 [1,0,7,9,3,0,5,6,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step76972 : Forces 13 101 10 [1,0,7,0,3,9,5,6,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step76973 : Forces 13 101 10 [1,0,7,0,3,0,5,6,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step36395 : Forces 13 101 9 [1,0,7,0,3,0,5,6,0,4,8,2] [] Required := by
  refine splitGap ?_ step76969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76970⟩, True.intro⟩, step76971⟩, True.intro⟩, step76972⟩, True.intro⟩, True.intro⟩, step76973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16320 : Forces 13 101 8 [1,0,7,0,3,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step36390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36391⟩, True.intro⟩, step36392⟩, True.intro⟩, step36393⟩, True.intro⟩, True.intro⟩, step36394⟩, True.intro⟩, step36395⟩, True.intro⟩
  decide +kernel

theorem step16321 : Forces 13 101 8 [1,0,0,7,3,0,5,6,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16322 : Forces 13 101 8 [1,0,0,0,3,7,5,6,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step16323 : Forces 13 101 8 [1,0,0,0,3,0,5,6,7,4,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step16324 : Forces 13 101 8 [1,0,0,0,3,0,5,6,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step7504 : Forces 13 101 7 [1,0,0,0,3,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step16318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16319⟩, step16320⟩, step16321⟩, True.intro⟩, step16322⟩, True.intro⟩, True.intro⟩, step16323⟩, True.intro⟩, step16324⟩, True.intro⟩
  decide +kernel

theorem step7505 : Forces 13 101 7 [1,0,0,0,3,0,5,0,6,4,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step16325 : Forces 13 101 8 [1,0,0,0,3,0,5,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step16326 : Forces 13 101 8 [1,7,0,0,3,0,5,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step76974 : Forces 13 101 10 [1,0,7,0,3,0,5,0,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76975 : Forces 13 101 10 [1,9,7,0,3,0,5,0,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step76976 : Forces 13 101 10 [1,0,7,9,3,0,5,0,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step76977 : Forces 13 101 10 [1,0,7,0,3,9,5,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step213662 : Forces 13 101 12 [1,0,7,0,3,0,5,9,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step213663 : Forces 13 101 12 [1,11,7,0,3,0,5,9,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step213664 : Forces 13 101 12 [1,0,7,11,3,0,5,9,0,4,6,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213665 : Forces 13 101 12 [1,0,7,0,3,11,5,9,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step213666 : Forces 13 101 12 [1,0,7,0,3,0,5,9,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step137037 : Forces 13 101 11 [1,0,7,0,3,0,5,9,0,4,6,2] [] Required := by
  refine splitGap ?_ step213662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213663⟩, True.intro⟩, step213664⟩, True.intro⟩, step213665⟩, True.intro⟩, True.intro⟩, step213666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76978 : Forces 13 101 10 [1,0,7,0,3,0,5,9,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step137037
  decide +kernel

theorem step76979 : Forces 13 101 10 [1,0,7,0,3,0,5,0,9,4,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36396 : Forces 13 101 9 [1,0,7,0,3,0,5,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step76974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76975⟩, True.intro⟩, step76976⟩, True.intro⟩, step76977⟩, True.intro⟩, step76978⟩, step76979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16327 : Forces 13 101 8 [1,0,7,0,3,0,5,0,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step36396
  decide +kernel

theorem step16328 : Forces 13 101 8 [1,0,0,7,3,0,5,0,0,4,6,2] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step16329 : Forces 13 101 8 [1,0,0,0,3,7,5,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step16330 : Forces 13 101 8 [1,0,0,0,3,0,5,7,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step16331 : Forces 13 101 8 [1,0,0,0,3,0,5,0,7,4,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step7506 : Forces 13 101 7 [1,0,0,0,3,0,5,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step16325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16326⟩, step16327⟩, step16328⟩, True.intro⟩, step16329⟩, True.intro⟩, step16330⟩, step16331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2966 : Forces 13 101 6 [1,0,0,0,3,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7500⟩, step7501⟩, step7502⟩, True.intro⟩, step7503⟩, True.intro⟩, step7504⟩, step7505⟩, True.intro⟩, step7506⟩, True.intro⟩
  decide +kernel

end Pure13L101
