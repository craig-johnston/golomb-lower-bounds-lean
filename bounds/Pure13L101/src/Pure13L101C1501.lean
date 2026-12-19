import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8570 : Forces 13 101 7 [1,0,5,0,4,0,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f1483162882),(1,p 0x19316a329a688e628d1083122082),(1,p 0x64c5a89a689e318a14840e1882)] ?_
  decide +kernel

theorem step41193 : Forces 13 101 9 [1,6,5,0,4,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step41194 : Forces 13 101 9 [1,6,5,8,4,0,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step41195 : Forces 13 101 9 [1,6,5,0,4,8,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step41196 : Forces 13 101 9 [1,6,5,0,4,0,8,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step85460 : Forces 13 101 10 [1,6,5,0,4,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85461 : Forces 13 101 10 [1,6,5,9,4,0,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step146737 : Forces 13 101 11 [1,6,5,0,4,9,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146738 : Forces 13 101 11 [1,6,5,10,4,9,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step424135 : Forces 13 101 15 [1,6,5,0,4,9,10,8,0,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step424136 : Forces 13 101 15 [1,6,5,14,4,9,10,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step424137 : Forces 13 101 15 [1,6,5,0,4,9,10,8,14,3,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a078c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step424138 : Forces 13 101 15 [1,6,5,0,4,9,10,8,0,3,14,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step387407 : Forces 13 101 14 [1,6,5,0,4,9,10,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step424135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424137⟩, True.intro⟩, step424138⟩, True.intro⟩
  decide +kernel

theorem step318375 : Forces 13 101 13 [1,6,5,0,4,9,10,8,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step387407
  decide +kernel

theorem step225092 : Forces 13 101 12 [1,6,5,0,4,9,10,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318375
  decide +kernel

theorem step146739 : Forces 13 101 11 [1,6,5,0,4,9,10,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step225092
  decide +kernel

theorem step146740 : Forces 13 101 11 [1,6,5,0,4,9,0,8,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step146741 : Forces 13 101 11 [1,6,5,0,4,9,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85462 : Forces 13 101 10 [1,6,5,0,4,9,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146738⟩, True.intro⟩, True.intro⟩, step146739⟩, True.intro⟩, step146740⟩, True.intro⟩, step146741⟩, True.intro⟩
  decide +kernel

theorem step146742 : Forces 13 101 11 [1,6,5,0,4,0,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146743 : Forces 13 101 11 [1,6,5,10,4,0,9,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step387408 : Forces 13 101 14 [1,6,5,0,4,10,9,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387409 : Forces 13 101 14 [1,6,5,13,4,10,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step387410 : Forces 13 101 14 [1,6,5,0,4,10,9,8,13,3,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b48c5a078c41862083102),(568,p 0x64c5a82108)] ?_
  decide +kernel

theorem step387411 : Forces 13 101 14 [1,6,5,0,4,10,9,8,0,3,13,2] [] Required := by
  refine priced 9999 [(769,p 0xc94940949c68c41852082902),(2308,p 0xa4a42108)] ?_
  decide +kernel

theorem step318376 : Forces 13 101 13 [1,6,5,0,4,10,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step387408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387410⟩, True.intro⟩, step387411⟩, True.intro⟩
  decide +kernel

theorem step225093 : Forces 13 101 12 [1,6,5,0,4,10,9,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318376
  decide +kernel

theorem step146744 : Forces 13 101 11 [1,6,5,0,4,10,9,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step225093
  decide +kernel

theorem step146745 : Forces 13 101 11 [1,6,5,0,4,0,9,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146746 : Forces 13 101 11 [1,6,5,0,4,0,9,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85463 : Forces 13 101 10 [1,6,5,0,4,0,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146743⟩, True.intro⟩, step146744⟩, True.intro⟩, True.intro⟩, step146745⟩, True.intro⟩, step146746⟩, True.intro⟩
  decide +kernel

theorem step85464 : Forces 13 101 10 [1,6,5,0,4,0,0,8,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85465 : Forces 13 101 10 [1,6,5,0,4,0,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41197 : Forces 13 101 9 [1,6,5,0,4,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85461⟩, True.intro⟩, step85462⟩, step85463⟩, True.intro⟩, step85464⟩, True.intro⟩, step85465⟩, True.intro⟩
  decide +kernel

theorem step41198 : Forces 13 101 9 [1,6,5,0,4,0,0,0,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step41199 : Forces 13 101 9 [1,6,5,0,4,0,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18589 : Forces 13 101 8 [1,6,5,0,4,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41194⟩, True.intro⟩, step41195⟩, step41196⟩, step41197⟩, step41198⟩, True.intro⟩, step41199⟩, True.intro⟩
  decide +kernel

theorem step8571 : Forces 13 101 7 [1,6,5,0,4,0,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18589
  decide +kernel

theorem step8572 : Forces 13 101 7 [1,0,5,6,4,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b519657549314418820c31a3082),(104,p 0xc98b51965754931439881cc31a3082),(48,p 0xc98b51965754831439881cc31a3082),(19,p 0xc98b51965744831439881cc3162882),(200,p 0xc98b519657448314318818c3162882),(200,p 0xc98b519655448314318818c3162882),(19,p 0xc98b5195d5448314318818c3162882),(19,p 0x64c5a8cae8a2398a18c4162882),(57,p 0x3262d46574511cc5122082),(38,p 0x3262d46554511cc5122082),(19,p 0x3262d455545118c5122082),(915,p 0x3262d455144f18c50e1882)] ?_
  decide +kernel

theorem step18590 : Forces 13 101 8 [1,0,5,0,4,6,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step18591 : Forces 13 101 8 [1,7,5,0,4,6,0,0,0,3,0,2] [] Required := by
  refine priced 10004 [(167,p 0x64c5a8cb2a94730939478e41862083102),(500,p 0x64c5a8cb2a92730839478c41862083102),(250,p 0x64c5a8aa288e73073942108),(916,p 0x3262d45513c73982108),(917,p 0x4210)] ?_
  decide +kernel

theorem step18592 : Forces 13 101 8 [1,0,5,7,4,6,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step18593 : Forces 13 101 8 [1,0,5,0,4,6,7,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41200 : Forces 13 101 9 [1,0,5,0,4,6,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step225094 : Forces 13 101 12 [1,8,5,0,4,6,0,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225095 : Forces 13 101 12 [1,8,5,11,4,6,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225096 : Forces 13 101 12 [1,8,5,0,4,6,11,7,0,3,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281a2906),(1,p 0x3262d454a4a02108)] ?_
  decide +kernel

theorem step225097 : Forces 13 101 12 [1,8,5,0,4,6,0,7,11,3,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step225098 : Forces 13 101 12 [1,8,5,0,4,6,0,7,0,3,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step146747 : Forces 13 101 11 [1,8,5,0,4,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step225094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225095⟩, True.intro⟩, True.intro⟩, step225096⟩, True.intro⟩, step225097⟩, True.intro⟩, step225098⟩, True.intro⟩
  decide +kernel

theorem step85466 : Forces 13 101 10 [1,8,5,0,4,6,0,7,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step146747
  decide +kernel

theorem step41201 : Forces 13 101 9 [1,8,5,0,4,6,0,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85466
  decide +kernel

theorem step41202 : Forces 13 101 9 [1,0,5,8,4,6,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41203 : Forces 13 101 9 [1,0,5,0,4,6,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41204 : Forces 13 101 9 [1,0,5,0,4,6,0,7,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41205 : Forces 13 101 9 [1,0,5,0,4,6,0,7,0,3,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step18594 : Forces 13 101 8 [1,0,5,0,4,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41201⟩, True.intro⟩, step41202⟩, True.intro⟩, True.intro⟩, step41203⟩, True.intro⟩, step41204⟩, True.intro⟩, step41205⟩, True.intro⟩
  decide +kernel

theorem step18595 : Forces 13 101 8 [1,0,5,0,4,6,0,0,7,3,0,2] [] Required := by
  refine collision 4 6 8 10 10 ?_
  decide +kernel

theorem step18596 : Forces 13 101 8 [1,0,5,0,4,6,0,0,0,3,7,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step8573 : Forces 13 101 7 [1,0,5,0,4,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18591⟩, True.intro⟩, step18592⟩, True.intro⟩, True.intro⟩, step18593⟩, step18594⟩, step18595⟩, True.intro⟩, step18596⟩, True.intro⟩
  decide +kernel

theorem step18597 : Forces 13 101 8 [1,0,5,0,4,0,6,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step18598 : Forces 13 101 8 [1,7,5,0,4,0,6,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step18599 : Forces 13 101 8 [1,0,5,7,4,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step18600 : Forces 13 101 8 [1,0,5,0,4,7,6,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41206 : Forces 13 101 9 [1,0,5,0,4,0,6,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41207 : Forces 13 101 9 [1,8,5,0,4,0,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step41208 : Forces 13 101 9 [1,0,5,8,4,0,6,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step41209 : Forces 13 101 9 [1,0,5,0,4,8,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41210 : Forces 13 101 9 [1,0,5,0,4,0,6,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41211 : Forces 13 101 9 [1,0,5,0,4,0,6,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step18601 : Forces 13 101 8 [1,0,5,0,4,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41207⟩, True.intro⟩, step41208⟩, True.intro⟩, step41209⟩, True.intro⟩, True.intro⟩, step41210⟩, True.intro⟩, step41211⟩, True.intro⟩
  decide +kernel

theorem step18602 : Forces 13 101 8 [1,0,5,0,4,0,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step41212 : Forces 13 101 9 [1,0,5,0,4,0,6,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step41213 : Forces 13 101 9 [1,8,5,0,4,0,6,0,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41214 : Forces 13 101 9 [1,0,5,8,4,0,6,0,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41215 : Forces 13 101 9 [1,0,5,0,4,8,6,0,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step225099 : Forces 13 101 12 [1,0,5,0,4,0,6,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225100 : Forces 13 101 12 [1,11,5,0,4,0,6,8,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225101 : Forces 13 101 12 [1,0,5,11,4,0,6,8,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step225102 : Forces 13 101 12 [1,0,5,0,4,11,6,8,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step225103 : Forces 13 101 12 [1,0,5,0,4,0,6,8,11,3,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146748 : Forces 13 101 11 [1,0,5,0,4,0,6,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step225099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225100⟩, True.intro⟩, step225101⟩, True.intro⟩, step225102⟩, True.intro⟩, True.intro⟩, step225103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85467 : Forces 13 101 10 [1,0,5,0,4,0,6,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146748
  decide +kernel

theorem step41216 : Forces 13 101 9 [1,0,5,0,4,0,6,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85467
  decide +kernel

theorem step41217 : Forces 13 101 9 [1,0,5,0,4,0,6,0,8,3,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18603 : Forces 13 101 8 [1,0,5,0,4,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41213⟩, True.intro⟩, step41214⟩, True.intro⟩, step41215⟩, True.intro⟩, step41216⟩, step41217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8574 : Forces 13 101 7 [1,0,5,0,4,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18598⟩, True.intro⟩, step18599⟩, True.intro⟩, step18600⟩, True.intro⟩, step18601⟩, step18602⟩, True.intro⟩, step18603⟩, True.intro⟩
  decide +kernel

theorem step18604 : Forces 13 101 8 [1,0,5,0,4,0,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step85468 : Forces 13 101 10 [1,7,5,0,4,0,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85469 : Forces 13 101 10 [1,7,5,9,4,0,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step85470 : Forces 13 101 10 [1,7,5,0,4,9,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step146749 : Forces 13 101 11 [1,7,5,0,4,0,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146750 : Forces 13 101 11 [1,7,5,10,4,0,9,6,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step146751 : Forces 13 101 11 [1,7,5,0,4,10,9,6,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146752 : Forces 13 101 11 [1,7,5,0,4,0,9,6,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146753 : Forces 13 101 11 [1,7,5,0,4,0,9,6,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85471 : Forces 13 101 10 [1,7,5,0,4,0,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146750⟩, True.intro⟩, step146751⟩, True.intro⟩, True.intro⟩, step146752⟩, True.intro⟩, step146753⟩, True.intro⟩
  decide +kernel

theorem step85472 : Forces 13 101 10 [1,7,5,0,4,0,0,6,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85473 : Forces 13 101 10 [1,7,5,0,4,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41218 : Forces 13 101 9 [1,7,5,0,4,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85469⟩, True.intro⟩, step85470⟩, step85471⟩, True.intro⟩, step85472⟩, True.intro⟩, step85473⟩, True.intro⟩
  decide +kernel

theorem step18605 : Forces 13 101 8 [1,7,5,0,4,0,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41218
  decide +kernel

theorem step18606 : Forces 13 101 8 [1,0,5,7,4,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step41219 : Forces 13 101 9 [1,0,5,0,4,7,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step146754 : Forces 13 101 11 [1,8,5,0,4,7,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146755 : Forces 13 101 11 [1,8,5,10,4,7,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step146756 : Forces 13 101 11 [1,8,5,0,4,7,10,6,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146757 : Forces 13 101 11 [1,8,5,0,4,7,0,6,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146758 : Forces 13 101 11 [1,8,5,0,4,7,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85474 : Forces 13 101 10 [1,8,5,0,4,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146755⟩, True.intro⟩, True.intro⟩, step146756⟩, True.intro⟩, step146757⟩, True.intro⟩, step146758⟩, True.intro⟩
  decide +kernel

theorem step41220 : Forces 13 101 9 [1,8,5,0,4,7,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85474
  decide +kernel

theorem step41221 : Forces 13 101 9 [1,0,5,8,4,7,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41222 : Forces 13 101 9 [1,0,5,0,4,7,8,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41223 : Forces 13 101 9 [1,0,5,0,4,7,0,6,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41224 : Forces 13 101 9 [1,0,5,0,4,7,0,6,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18607 : Forces 13 101 8 [1,0,5,0,4,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41220⟩, True.intro⟩, step41221⟩, True.intro⟩, True.intro⟩, step41222⟩, True.intro⟩, step41223⟩, True.intro⟩, step41224⟩, True.intro⟩
  decide +kernel

theorem step41225 : Forces 13 101 9 [1,0,5,0,4,0,7,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41226 : Forces 13 101 9 [1,8,5,0,4,0,7,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step41227 : Forces 13 101 9 [1,0,5,8,4,0,7,6,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step41228 : Forces 13 101 9 [1,0,5,0,4,8,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41229 : Forces 13 101 9 [1,0,5,0,4,0,7,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41230 : Forces 13 101 9 [1,0,5,0,4,0,7,6,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step18608 : Forces 13 101 8 [1,0,5,0,4,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41226⟩, True.intro⟩, step41227⟩, True.intro⟩, step41228⟩, True.intro⟩, True.intro⟩, step41229⟩, True.intro⟩, step41230⟩, True.intro⟩
  decide +kernel

theorem step18609 : Forces 13 101 8 [1,0,5,0,4,0,0,6,7,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step41231 : Forces 13 101 9 [1,0,5,0,4,0,0,6,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step41232 : Forces 13 101 9 [1,8,5,0,4,0,0,6,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41233 : Forces 13 101 9 [1,0,5,8,4,0,0,6,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41234 : Forces 13 101 9 [1,0,5,0,4,8,0,6,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step225104 : Forces 13 101 12 [1,0,5,0,4,0,8,6,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225105 : Forces 13 101 12 [1,11,5,0,4,0,8,6,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225106 : Forces 13 101 12 [1,0,5,11,4,0,8,6,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step225107 : Forces 13 101 12 [1,0,5,0,4,11,8,6,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step225108 : Forces 13 101 12 [1,0,5,0,4,0,8,6,11,3,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146759 : Forces 13 101 11 [1,0,5,0,4,0,8,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step225104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225105⟩, True.intro⟩, step225106⟩, True.intro⟩, step225107⟩, True.intro⟩, True.intro⟩, step225108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85475 : Forces 13 101 10 [1,0,5,0,4,0,8,6,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146759
  decide +kernel

theorem step41235 : Forces 13 101 9 [1,0,5,0,4,0,8,6,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85475
  decide +kernel

theorem step41236 : Forces 13 101 9 [1,0,5,0,4,0,0,6,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step18610 : Forces 13 101 8 [1,0,5,0,4,0,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step41231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41232⟩, True.intro⟩, step41233⟩, True.intro⟩, step41234⟩, step41235⟩, True.intro⟩, step41236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8575 : Forces 13 101 7 [1,0,5,0,4,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18605⟩, True.intro⟩, step18606⟩, True.intro⟩, step18607⟩, step18608⟩, True.intro⟩, step18609⟩, True.intro⟩, step18610⟩, True.intro⟩
  decide +kernel

theorem step8576 : Forces 13 101 7 [1,0,5,0,4,0,0,0,6,3,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step18611 : Forces 13 101 8 [1,0,5,0,4,0,0,0,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step18612 : Forces 13 101 8 [1,7,5,0,4,0,0,0,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18613 : Forces 13 101 8 [1,0,5,7,4,0,0,0,0,3,6,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step18614 : Forces 13 101 8 [1,0,5,0,4,7,0,0,0,3,6,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step18615 : Forces 13 101 8 [1,0,5,0,4,0,7,0,0,3,6,2] [] Required := by
  refine priced 10002 [(114,p 0x1964c41c890628f1c83162882),(113,p 0x1964a41c890628f1c83162882),(114,p 0x1964a41c890628d1883162882),(682,p 0x1954841c88e628b14830e1882),(1136,p 0x1544841c78c628b10830e1882),(682,p 0x4210)] ?_
  decide +kernel

theorem step146760 : Forces 13 101 11 [1,0,5,0,4,0,0,7,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step146761 : Forces 13 101 11 [1,10,5,0,4,0,0,7,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146762 : Forces 13 101 11 [1,0,5,10,4,0,0,7,0,3,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step146763 : Forces 13 101 11 [1,0,5,0,4,10,0,7,0,3,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98941520e610728d1883162882),(1,p 0x1ce70a1082),(1,p 0x39ce)] ?_
  decide +kernel

theorem step318377 : Forces 13 101 13 [1,0,5,0,4,0,10,7,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step318378 : Forces 13 101 13 [1,12,5,0,4,0,10,7,0,3,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step318379 : Forces 13 101 13 [1,0,5,12,4,0,10,7,0,3,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387412 : Forces 13 101 14 [1,0,5,0,4,12,10,7,0,3,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step441244 : Forces 13 101 16 [1,13,5,0,4,12,10,7,0,3,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step441245 : Forces 13 101 16 [1,13,5,15,4,12,10,7,0,3,6,2] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step441246 : Forces 13 101 16 [1,13,5,0,4,12,10,7,15,3,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step424139 : Forces 13 101 15 [1,13,5,0,4,12,10,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step441244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387413 : Forces 13 101 14 [1,13,5,0,4,12,10,7,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step424139
  decide +kernel

theorem step387414 : Forces 13 101 14 [1,0,5,13,4,12,10,7,0,3,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step387415 : Forces 13 101 14 [1,0,5,0,4,12,10,7,13,3,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step318380 : Forces 13 101 13 [1,0,5,0,4,12,10,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step387412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387413⟩, True.intro⟩, step387414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318381 : Forces 13 101 13 [1,0,5,0,4,0,10,7,12,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step225109 : Forces 13 101 12 [1,0,5,0,4,0,10,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step318377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318378⟩, True.intro⟩, step318379⟩, True.intro⟩, step318380⟩, True.intro⟩, True.intro⟩, step318381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146764 : Forces 13 101 11 [1,0,5,0,4,0,10,7,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225109
  decide +kernel

theorem step146765 : Forces 13 101 11 [1,0,5,0,4,0,0,7,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step85476 : Forces 13 101 10 [1,0,5,0,4,0,0,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step146760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146761⟩, True.intro⟩, step146762⟩, True.intro⟩, step146763⟩, step146764⟩, True.intro⟩, step146765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41237 : Forces 13 101 9 [1,0,5,0,4,0,0,7,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85476
  decide +kernel

theorem step18616 : Forces 13 101 8 [1,0,5,0,4,0,0,7,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41237
  decide +kernel

theorem step18617 : Forces 13 101 8 [1,0,5,0,4,0,0,0,7,3,6,2] [] Required := by
  refine priced 9998 [(105,p 0xcaa990628f1883162882),(489,p 0xca6990628f1483162882),(105,p 0xca678e628f1483162882),(175,p 0x9a278e628d14830e1882),(839,p 0x2689e318a14840e1882),(175,p 0x2279e318a14840a1082)] ?_
  decide +kernel

theorem step8577 : Forces 13 101 7 [1,0,5,0,4,0,0,0,0,3,6,2] [] Required := by
  refine splitGap ?_ step18611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18612⟩, True.intro⟩, step18613⟩, True.intro⟩, step18614⟩, step18615⟩, step18616⟩, step18617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3265 : Forces 13 101 6 [1,0,5,0,4,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8571⟩, True.intro⟩, step8572⟩, True.intro⟩, step8573⟩, step8574⟩, step8575⟩, step8576⟩, True.intro⟩, step8577⟩, True.intro⟩
  decide +kernel

theorem step3266 : Forces 13 101 6 [1,0,0,5,4,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(765,p 0x19316a32caa89062883106962882),(102,p 0x19316a32aa288e62873105962882),(102,p 0x19316a32aa288e62873105922082),(102,p 0x19316a32aa278e62873105922082),(153,p 0x3262d44d13cd18c50a1082),(358,p 0x64c5a84a521ce70a1082)] ?_
  decide +kernel

end Pure13L101
