import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8578 : Forces 13 101 7 [1,0,0,0,4,5,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step41238 : Forces 13 101 9 [1,6,0,0,4,5,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step41239 : Forces 13 101 9 [1,6,8,0,4,5,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(217,p 0x64c5a8cb2a94730939478c41862083102),(435,p 0x64c5a8cb2a92730839478c41862083102),(326,p 0x64c5a8aa288e73073942908),(870,p 0x3262d45513c73982108),(869,p 0x4210)] ?_
  decide +kernel

theorem step41240 : Forces 13 101 9 [1,6,0,8,4,5,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8cb2a90730839441c834618830c2),(834,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step41241 : Forces 13 101 9 [1,6,0,0,4,5,8,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step146766 : Forces 13 101 11 [1,6,0,0,4,5,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step225110 : Forces 13 101 12 [1,6,10,0,4,5,0,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225111 : Forces 13 101 12 [1,6,10,11,4,5,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225112 : Forces 13 101 12 [1,6,10,0,4,5,11,8,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step225113 : Forces 13 101 12 [1,6,10,0,4,5,0,8,11,3,0,2] [] Required := by
  refine priced 5002 [(278,p 0x19316a18b48c5a0a94730a39478c41862083102),(347,p 0x3262d44473982908),(347,p 0xc98b50739c2908)] ?_
  decide +kernel

theorem step225114 : Forces 13 101 12 [1,6,10,0,4,5,0,8,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step146767 : Forces 13 101 11 [1,6,10,0,4,5,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step225110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225111⟩, True.intro⟩, True.intro⟩, step225112⟩, True.intro⟩, step225113⟩, True.intro⟩, step225114⟩, True.intro⟩
  decide +kernel

theorem step146768 : Forces 13 101 11 [1,6,0,10,4,5,0,8,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x19316a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step146769 : Forces 13 101 11 [1,6,0,0,4,5,10,8,0,3,0,2] [] Required := by
  refine priced 9998 [(263,p 0x3262d464c4a0624e31261892933c618830c2),(1316,p 0x64c5a8a92940d24318818c2),(263,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146770 : Forces 13 101 11 [1,6,0,0,4,5,0,8,10,3,0,2] [] Required := by
  refine priced 10003 [(469,p 0x3262d4316918b41528e614728f34618830c2),(781,p 0x19316a18b49120e60e728d24318818c2),(391,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step225115 : Forces 13 101 12 [1,6,0,0,4,5,0,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step424140 : Forces 13 101 15 [1,6,11,0,4,5,0,8,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step424141 : Forces 13 101 15 [1,6,11,14,4,5,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step424142 : Forces 13 101 15 [1,6,11,0,4,5,14,8,0,3,10,2] [] Required := by
  refine priced 5 [(1,p 0x5494a03108),(1,p 0xa4a42908)] ?_
  decide +kernel

theorem step424143 : Forces 13 101 15 [1,6,11,0,4,5,0,8,14,3,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step387416 : Forces 13 101 14 [1,6,11,0,4,5,0,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step424140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424141⟩, True.intro⟩, True.intro⟩, step424142⟩, True.intro⟩, step424143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318382 : Forces 13 101 13 [1,6,11,0,4,5,0,8,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387416
  decide +kernel

theorem step225116 : Forces 13 101 12 [1,6,11,0,4,5,0,8,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318382
  decide +kernel

theorem step225117 : Forces 13 101 12 [1,6,0,11,4,5,0,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step225118 : Forces 13 101 12 [1,6,0,0,4,5,11,8,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x29291218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step225119 : Forces 13 101 12 [1,6,0,0,4,5,0,8,11,3,10,2] [] Required := by
  refine priced 3 [(1,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step146771 : Forces 13 101 11 [1,6,0,0,4,5,0,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step225115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225116⟩, step225117⟩, True.intro⟩, True.intro⟩, step225118⟩, True.intro⟩, step225119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85477 : Forces 13 101 10 [1,6,0,0,4,5,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146767⟩, step146768⟩, True.intro⟩, True.intro⟩, step146769⟩, True.intro⟩, step146770⟩, True.intro⟩, step146771⟩, True.intro⟩
  decide +kernel

theorem step41242 : Forces 13 101 9 [1,6,0,0,4,5,0,8,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step85477
  decide +kernel

theorem step41243 : Forces 13 101 9 [1,6,0,0,4,5,0,0,8,3,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d254f1ce60e728d24318818c2),(294,p 0x64c5a862d254f1ce60e728b1c318818c2),(295,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step41244 : Forces 13 101 9 [1,6,0,0,4,5,0,0,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0xaa278e730b1c318818c2),(1,p 0x5511ce71218c6),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step18618 : Forces 13 101 8 [1,6,0,0,4,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41239⟩, step41240⟩, True.intro⟩, True.intro⟩, step41241⟩, step41242⟩, step41243⟩, True.intro⟩, step41244⟩, True.intro⟩
  decide +kernel

theorem step8579 : Forces 13 101 7 [1,6,0,0,4,5,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18618
  decide +kernel

theorem step18619 : Forces 13 101 8 [1,0,6,0,4,5,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step18620 : Forces 13 101 8 [1,7,6,0,4,5,0,0,0,3,0,2] [] Required := by
  refine priced 10004 [(167,p 0x64c5a8cb2a94730939478e41862083102),(500,p 0x64c5a8cb2a92730839478c41862083102),(250,p 0x64c5a8aa288e73073942108),(916,p 0x3262d45513c73982108),(917,p 0x4210)] ?_
  decide +kernel

theorem step18621 : Forces 13 101 8 [1,0,6,7,4,5,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step18622 : Forces 13 101 8 [1,0,6,0,4,5,7,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41245 : Forces 13 101 9 [1,0,6,0,4,5,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41246 : Forces 13 101 9 [1,8,6,0,4,5,0,7,0,3,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step41247 : Forces 13 101 9 [1,0,6,8,4,5,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41248 : Forces 13 101 9 [1,0,6,0,4,5,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41249 : Forces 13 101 9 [1,0,6,0,4,5,0,7,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41250 : Forces 13 101 9 [1,0,6,0,4,5,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941120e610728d1883121882),(834,p 0xc94941120e60e728d14830e1882),(833,p 0x1ce70a1082),(417,p 0xa1082)] ?_
  decide +kernel

theorem step18623 : Forces 13 101 8 [1,0,6,0,4,5,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41246⟩, True.intro⟩, step41247⟩, True.intro⟩, True.intro⟩, step41248⟩, True.intro⟩, step41249⟩, True.intro⟩, step41250⟩, True.intro⟩
  decide +kernel

theorem step18624 : Forces 13 101 8 [1,0,6,0,4,5,0,0,7,3,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step18625 : Forces 13 101 8 [1,0,6,0,4,5,0,0,0,3,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8580 : Forces 13 101 7 [1,0,6,0,4,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18620⟩, True.intro⟩, step18621⟩, True.intro⟩, True.intro⟩, step18622⟩, step18623⟩, step18624⟩, True.intro⟩, step18625⟩, True.intro⟩
  decide +kernel

theorem step8581 : Forces 13 101 7 [1,0,0,6,4,5,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step8582 : Forces 13 101 7 [1,0,0,0,4,5,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step18626 : Forces 13 101 8 [1,0,0,0,4,5,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step146772 : Forces 13 101 11 [1,7,0,0,4,5,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step225120 : Forces 13 101 12 [1,7,10,0,4,5,0,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225121 : Forces 13 101 12 [1,7,10,11,4,5,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225122 : Forces 13 101 12 [1,7,10,0,4,5,11,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step225123 : Forces 13 101 12 [1,7,10,0,4,5,0,6,11,3,0,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step318383 : Forces 13 101 13 [1,7,10,0,4,5,0,6,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step318384 : Forces 13 101 13 [1,7,10,12,4,5,0,6,0,3,11,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step318385 : Forces 13 101 13 [1,7,10,0,4,5,12,6,0,3,11,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step318386 : Forces 13 101 13 [1,7,10,0,4,5,0,6,12,3,11,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step225124 : Forces 13 101 12 [1,7,10,0,4,5,0,6,0,3,11,2] [] Required := by
  refine splitGap ?_ step318383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318384⟩, True.intro⟩, True.intro⟩, step318385⟩, True.intro⟩, step318386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146773 : Forces 13 101 11 [1,7,10,0,4,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step225120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225121⟩, True.intro⟩, True.intro⟩, step225122⟩, True.intro⟩, step225123⟩, True.intro⟩, step225124⟩, True.intro⟩
  decide +kernel

theorem step146774 : Forces 13 101 11 [1,7,0,10,4,5,0,6,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x19316a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step146775 : Forces 13 101 11 [1,7,0,0,4,5,10,6,0,3,0,2] [] Required := by
  refine priced 9998 [(263,p 0x3262d464c4a0624e31261892933c618830c2),(1316,p 0x64c5a8a92940d24318818c2),(263,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146776 : Forces 13 101 11 [1,7,0,0,4,5,0,6,10,3,0,2] [] Required := by
  refine priced 10003 [(469,p 0x3262d4316918b41528e614728f34618830c2),(781,p 0x19316a18b49120e60e728d24318818c2),(391,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step225125 : Forces 13 101 12 [1,7,0,0,4,5,0,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step424144 : Forces 13 101 15 [1,7,11,0,4,5,0,6,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step424145 : Forces 13 101 15 [1,7,11,14,4,5,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step424146 : Forces 13 101 15 [1,7,11,0,4,5,14,6,0,3,10,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step424147 : Forces 13 101 15 [1,7,11,0,4,5,0,6,14,3,10,2] [] Required := by
  refine priced 10001 [(1667,p 0x2241cc1ce51a2106),(1666,p 0x739c2908)] ?_
  decide +kernel

theorem step387417 : Forces 13 101 14 [1,7,11,0,4,5,0,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step424144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424145⟩, True.intro⟩, True.intro⟩, step424146⟩, True.intro⟩, step424147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318387 : Forces 13 101 13 [1,7,11,0,4,5,0,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387417
  decide +kernel

theorem step225126 : Forces 13 101 12 [1,7,11,0,4,5,0,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318387
  decide +kernel

theorem step225127 : Forces 13 101 12 [1,7,0,11,4,5,0,6,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step225128 : Forces 13 101 12 [1,7,0,0,4,5,11,6,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x29291218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step225129 : Forces 13 101 12 [1,7,0,0,4,5,0,6,11,3,10,2] [] Required := by
  refine priced 10005 [(725,p 0x1528e612728f34618830c2),(145,p 0x1324e612728d24318818c2),(724,p 0x18c6)] ?_
  decide +kernel

theorem step146777 : Forces 13 101 11 [1,7,0,0,4,5,0,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step225125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225126⟩, step225127⟩, True.intro⟩, True.intro⟩, step225128⟩, True.intro⟩, step225129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85478 : Forces 13 101 10 [1,7,0,0,4,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146773⟩, step146774⟩, True.intro⟩, True.intro⟩, step146775⟩, True.intro⟩, step146776⟩, True.intro⟩, step146777⟩, True.intro⟩
  decide +kernel

theorem step41251 : Forces 13 101 9 [1,7,0,0,4,5,0,6,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step85478
  decide +kernel

theorem step18627 : Forces 13 101 8 [1,7,0,0,4,5,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41251
  decide +kernel

theorem step41252 : Forces 13 101 9 [1,0,7,0,4,5,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41253 : Forces 13 101 9 [1,8,7,0,4,5,0,6,0,3,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step41254 : Forces 13 101 9 [1,0,7,8,4,5,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41255 : Forces 13 101 9 [1,0,7,0,4,5,8,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41256 : Forces 13 101 9 [1,0,7,0,4,5,0,6,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41257 : Forces 13 101 9 [1,0,7,0,4,5,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941120e610728d1883121882),(834,p 0xc94941120e60e728d14830e1882),(833,p 0x1ce70a1082),(417,p 0xa1082)] ?_
  decide +kernel

theorem step18628 : Forces 13 101 8 [1,0,7,0,4,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41253⟩, True.intro⟩, step41254⟩, True.intro⟩, True.intro⟩, step41255⟩, True.intro⟩, step41256⟩, True.intro⟩, step41257⟩, True.intro⟩
  decide +kernel

theorem step18629 : Forces 13 101 8 [1,0,0,7,4,5,0,6,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18630 : Forces 13 101 8 [1,0,0,0,4,5,7,6,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18631 : Forces 13 101 8 [1,0,0,0,4,5,0,6,7,3,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step18632 : Forces 13 101 8 [1,0,0,0,4,5,0,6,0,3,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8583 : Forces 13 101 7 [1,0,0,0,4,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18627⟩, step18628⟩, step18629⟩, True.intro⟩, True.intro⟩, step18630⟩, True.intro⟩, step18631⟩, True.intro⟩, step18632⟩, True.intro⟩
  decide +kernel

theorem step8584 : Forces 13 101 7 [1,0,0,0,4,5,0,0,6,3,0,2] [] Required := by
  refine collision 4 6 8 10 9 ?_
  decide +kernel

theorem step8585 : Forces 13 101 7 [1,0,0,0,4,5,0,0,0,3,6,2] [] Required := by
  refine collision 4 6 9 11 9 ?_
  decide +kernel

theorem step3267 : Forces 13 101 6 [1,0,0,0,4,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8579⟩, step8580⟩, step8581⟩, True.intro⟩, True.intro⟩, step8582⟩, step8583⟩, step8584⟩, True.intro⟩, step8585⟩, True.intro⟩
  decide +kernel

end Pure13L101
