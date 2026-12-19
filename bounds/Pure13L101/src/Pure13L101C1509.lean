import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8627 : Forces 13 101 7 [1,0,0,0,5,4,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step41405 : Forces 13 101 9 [1,6,0,0,5,4,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step41406 : Forces 13 101 9 [1,6,8,0,5,4,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(217,p 0x64c5a8cb2a94730939478c41862083102),(435,p 0x64c5a8cb2a92730839478c41862083102),(326,p 0x64c5a8aa288e73073942908),(870,p 0x3262d45513c73982108),(869,p 0x4210)] ?_
  decide +kernel

theorem step41407 : Forces 13 101 9 [1,6,0,8,5,4,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(440,p 0x64c5a8cb2a94730839441c834618830c2),(315,p 0x64c5a8cb2990730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step41408 : Forces 13 101 9 [1,6,0,0,5,4,8,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step146968 : Forces 13 101 11 [1,6,0,0,5,4,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step225178 : Forces 13 101 12 [1,6,10,0,5,4,0,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225179 : Forces 13 101 12 [1,6,10,11,5,4,0,8,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step225180 : Forces 13 101 12 [1,6,10,0,5,4,11,8,0,3,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281a2906),(1,p 0x3262d454a4a02108)] ?_
  decide +kernel

theorem step225181 : Forces 13 101 12 [1,6,10,0,5,4,0,8,11,3,0,2] [] Required := by
  refine priced 5002 [(278,p 0x19316a18b48c5a0a94730a39478c41862083102),(347,p 0x3262d44473982908),(347,p 0xc98b50739c2908)] ?_
  decide +kernel

theorem step225182 : Forces 13 101 12 [1,6,10,0,5,4,0,8,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step146969 : Forces 13 101 11 [1,6,10,0,5,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step225178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225179⟩, True.intro⟩, True.intro⟩, step225180⟩, True.intro⟩, step225181⟩, True.intro⟩, step225182⟩, True.intro⟩
  decide +kernel

theorem step146970 : Forces 13 101 11 [1,6,0,10,5,4,0,8,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x19316a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step146971 : Forces 13 101 11 [1,6,0,0,5,4,10,8,0,3,0,2] [] Required := by
  refine priced 9998 [(263,p 0x3262d464c4a0624e31261892933c618830c2),(1316,p 0x64c5a8a92940d24318818c2),(263,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146972 : Forces 13 101 11 [1,6,0,0,5,4,0,8,10,3,0,2] [] Required := by
  refine priced 10003 [(469,p 0x3262d4316918b41528e614728f34618830c2),(781,p 0x19316a18b49120e60e728d24318818c2),(391,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step225183 : Forces 13 101 12 [1,6,0,0,5,4,0,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step424204 : Forces 13 101 15 [1,6,11,0,5,4,0,8,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step424205 : Forces 13 101 15 [1,6,11,14,5,4,0,8,0,3,10,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step424206 : Forces 13 101 15 [1,6,11,0,5,4,14,8,0,3,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step424207 : Forces 13 101 15 [1,6,11,0,5,4,0,8,14,3,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step387447 : Forces 13 101 14 [1,6,11,0,5,4,0,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step424204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424205⟩, True.intro⟩, True.intro⟩, step424206⟩, True.intro⟩, step424207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318433 : Forces 13 101 13 [1,6,11,0,5,4,0,8,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387447
  decide +kernel

theorem step225184 : Forces 13 101 12 [1,6,11,0,5,4,0,8,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318433
  decide +kernel

theorem step225185 : Forces 13 101 12 [1,6,0,11,5,4,0,8,0,3,10,2] [] Required := by
  refine priced 9997 [(625,p 0x64c4a0a94730939441c834618830c2),(208,p 0x64c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step225186 : Forces 13 101 12 [1,6,0,0,5,4,11,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step225187 : Forces 13 101 12 [1,6,0,0,5,4,0,8,11,3,10,2] [] Required := by
  refine priced 3 [(1,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step146973 : Forces 13 101 11 [1,6,0,0,5,4,0,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step225183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225184⟩, step225185⟩, True.intro⟩, True.intro⟩, step225186⟩, True.intro⟩, step225187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85712 : Forces 13 101 10 [1,6,0,0,5,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146969⟩, step146970⟩, True.intro⟩, True.intro⟩, step146971⟩, True.intro⟩, step146972⟩, True.intro⟩, step146973⟩, True.intro⟩
  decide +kernel

theorem step41409 : Forces 13 101 9 [1,6,0,0,5,4,0,8,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step85712
  decide +kernel

theorem step41410 : Forces 13 101 9 [1,6,0,0,5,4,0,0,8,3,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d254f1ce60e728d24318818c2),(294,p 0x64c5a862d254f1ce60e728b1c318818c2),(295,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step41411 : Forces 13 101 9 [1,6,0,0,5,4,0,0,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0xaa278e730b1c318818c2),(1,p 0x5511ce71218c6),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step18730 : Forces 13 101 8 [1,6,0,0,5,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41406⟩, step41407⟩, True.intro⟩, True.intro⟩, step41408⟩, step41409⟩, step41410⟩, True.intro⟩, step41411⟩, True.intro⟩
  decide +kernel

theorem step8628 : Forces 13 101 7 [1,6,0,0,5,4,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18730
  decide +kernel

theorem step18731 : Forces 13 101 8 [1,0,6,0,5,4,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step18732 : Forces 13 101 8 [1,7,6,0,5,4,0,0,0,3,0,2] [] Required := by
  refine priced 10004 [(167,p 0x64c5a8cb2a94730939478e41862083102),(500,p 0x64c5a8cb2a92730839478c41862083102),(250,p 0x64c5a8aa288e73073942108),(916,p 0x3262d45513c73982108),(917,p 0x4210)] ?_
  decide +kernel

theorem step18733 : Forces 13 101 8 [1,0,6,7,5,4,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step18734 : Forces 13 101 8 [1,0,6,0,5,4,7,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41412 : Forces 13 101 9 [1,0,6,0,5,4,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41413 : Forces 13 101 9 [1,8,6,0,5,4,0,7,0,3,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step41414 : Forces 13 101 9 [1,0,6,8,5,4,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41415 : Forces 13 101 9 [1,0,6,0,5,4,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41416 : Forces 13 101 9 [1,0,6,0,5,4,0,7,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41417 : Forces 13 101 9 [1,0,6,0,5,4,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941120e610728d1883121882),(834,p 0xc94941120e60e728d14830e1882),(833,p 0x1ce70a1082),(417,p 0xa1082)] ?_
  decide +kernel

theorem step18735 : Forces 13 101 8 [1,0,6,0,5,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41413⟩, True.intro⟩, step41414⟩, True.intro⟩, True.intro⟩, step41415⟩, True.intro⟩, step41416⟩, True.intro⟩, step41417⟩, True.intro⟩
  decide +kernel

theorem step18736 : Forces 13 101 8 [1,0,6,0,5,4,0,0,7,3,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step18737 : Forces 13 101 8 [1,0,6,0,5,4,0,0,0,3,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8629 : Forces 13 101 7 [1,0,6,0,5,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18732⟩, True.intro⟩, step18733⟩, True.intro⟩, True.intro⟩, step18734⟩, step18735⟩, step18736⟩, True.intro⟩, step18737⟩, True.intro⟩
  decide +kernel

theorem step8630 : Forces 13 101 7 [1,0,0,6,5,4,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step8631 : Forces 13 101 7 [1,0,0,0,5,4,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step18738 : Forces 13 101 8 [1,0,0,0,5,4,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step146974 : Forces 13 101 11 [1,7,0,0,5,4,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step225188 : Forces 13 101 12 [1,7,10,0,5,4,0,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225189 : Forces 13 101 12 [1,7,10,11,5,4,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225190 : Forces 13 101 12 [1,7,10,0,5,4,11,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step225191 : Forces 13 101 12 [1,7,10,0,5,4,0,6,11,3,0,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step318434 : Forces 13 101 13 [1,7,10,0,5,4,0,6,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step318435 : Forces 13 101 13 [1,7,10,12,5,4,0,6,0,3,11,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step318436 : Forces 13 101 13 [1,7,10,0,5,4,12,6,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step318437 : Forces 13 101 13 [1,7,10,0,5,4,0,6,12,3,11,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step225192 : Forces 13 101 12 [1,7,10,0,5,4,0,6,0,3,11,2] [] Required := by
  refine splitGap ?_ step318434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318435⟩, True.intro⟩, True.intro⟩, step318436⟩, True.intro⟩, step318437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146975 : Forces 13 101 11 [1,7,10,0,5,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step225188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225189⟩, True.intro⟩, True.intro⟩, step225190⟩, True.intro⟩, step225191⟩, True.intro⟩, step225192⟩, True.intro⟩
  decide +kernel

theorem step146976 : Forces 13 101 11 [1,7,0,10,5,4,0,6,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x19316a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step146977 : Forces 13 101 11 [1,7,0,0,5,4,10,6,0,3,0,2] [] Required := by
  refine priced 9998 [(263,p 0x3262d464c4a0624e31261892933c618830c2),(1316,p 0x64c5a8a92940d24318818c2),(263,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146978 : Forces 13 101 11 [1,7,0,0,5,4,0,6,10,3,0,2] [] Required := by
  refine priced 10003 [(469,p 0x3262d4316918b41528e614728f34618830c2),(781,p 0x19316a18b49120e60e728d24318818c2),(391,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step225193 : Forces 13 101 12 [1,7,0,0,5,4,0,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step424208 : Forces 13 101 15 [1,7,11,0,5,4,0,6,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step424209 : Forces 13 101 15 [1,7,11,14,5,4,0,6,0,3,10,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step424210 : Forces 13 101 15 [1,7,11,0,5,4,14,6,0,3,10,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step424211 : Forces 13 101 15 [1,7,11,0,5,4,0,6,14,3,10,2] [] Required := by
  refine priced 10001 [(1667,p 0x2241cc1ce51a2106),(1666,p 0x739c2908)] ?_
  decide +kernel

theorem step387448 : Forces 13 101 14 [1,7,11,0,5,4,0,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step424208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424209⟩, True.intro⟩, True.intro⟩, step424210⟩, True.intro⟩, step424211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318438 : Forces 13 101 13 [1,7,11,0,5,4,0,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387448
  decide +kernel

theorem step225194 : Forces 13 101 12 [1,7,11,0,5,4,0,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318438
  decide +kernel

theorem step225195 : Forces 13 101 12 [1,7,0,11,5,4,0,6,0,3,10,2] [] Required := by
  refine priced 9997 [(625,p 0x64c4a0a94730939441c834618830c2),(208,p 0x64c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step225196 : Forces 13 101 12 [1,7,0,0,5,4,11,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step225197 : Forces 13 101 12 [1,7,0,0,5,4,0,6,11,3,10,2] [] Required := by
  refine priced 10005 [(725,p 0x1528e612728f34618830c2),(145,p 0x1324e612728d24318818c2),(724,p 0x18c6)] ?_
  decide +kernel

theorem step146979 : Forces 13 101 11 [1,7,0,0,5,4,0,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step225193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225194⟩, step225195⟩, True.intro⟩, True.intro⟩, step225196⟩, True.intro⟩, step225197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85713 : Forces 13 101 10 [1,7,0,0,5,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146975⟩, step146976⟩, True.intro⟩, True.intro⟩, step146977⟩, True.intro⟩, step146978⟩, True.intro⟩, step146979⟩, True.intro⟩
  decide +kernel

theorem step41418 : Forces 13 101 9 [1,7,0,0,5,4,0,6,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step85713
  decide +kernel

theorem step18739 : Forces 13 101 8 [1,7,0,0,5,4,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41418
  decide +kernel

theorem step41419 : Forces 13 101 9 [1,0,7,0,5,4,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41420 : Forces 13 101 9 [1,8,7,0,5,4,0,6,0,3,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step41421 : Forces 13 101 9 [1,0,7,8,5,4,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41422 : Forces 13 101 9 [1,0,7,0,5,4,8,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41423 : Forces 13 101 9 [1,0,7,0,5,4,0,6,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41424 : Forces 13 101 9 [1,0,7,0,5,4,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941120e610728d1883121882),(834,p 0xc94941120e60e728d14830e1882),(833,p 0x1ce70a1082),(417,p 0xa1082)] ?_
  decide +kernel

theorem step18740 : Forces 13 101 8 [1,0,7,0,5,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41420⟩, True.intro⟩, step41421⟩, True.intro⟩, True.intro⟩, step41422⟩, True.intro⟩, step41423⟩, True.intro⟩, step41424⟩, True.intro⟩
  decide +kernel

theorem step18741 : Forces 13 101 8 [1,0,0,7,5,4,0,6,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18742 : Forces 13 101 8 [1,0,0,0,5,4,7,6,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step18743 : Forces 13 101 8 [1,0,0,0,5,4,0,6,7,3,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step18744 : Forces 13 101 8 [1,0,0,0,5,4,0,6,0,3,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8632 : Forces 13 101 7 [1,0,0,0,5,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18739⟩, step18740⟩, step18741⟩, True.intro⟩, True.intro⟩, step18742⟩, True.intro⟩, step18743⟩, True.intro⟩, step18744⟩, True.intro⟩
  decide +kernel

theorem step8633 : Forces 13 101 7 [1,0,0,0,5,4,0,0,6,3,0,2] [] Required := by
  refine collision 4 6 8 10 9 ?_
  decide +kernel

theorem step8634 : Forces 13 101 7 [1,0,0,0,5,4,0,0,0,3,6,2] [] Required := by
  refine collision 4 6 9 11 9 ?_
  decide +kernel

theorem step3276 : Forces 13 101 6 [1,0,0,0,5,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8628⟩, step8629⟩, step8630⟩, True.intro⟩, True.intro⟩, step8631⟩, step8632⟩, step8633⟩, True.intro⟩, step8634⟩, True.intro⟩
  decide +kernel

theorem step8635 : Forces 13 101 7 [1,0,0,0,0,4,5,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92838941889e5962882),(1,p 0x19316a32992838841879a4922082),(1,p 0xc98b5134c841c69638e1882)] ?_
  decide +kernel

theorem step41425 : Forces 13 101 9 [1,6,0,0,0,4,5,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step41426 : Forces 13 101 9 [1,6,8,0,0,4,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(417,p 0x64c5a8caa520e29062278c41842082102),(416,p 0x64c5a8caa4a0e21061e68841842082102),(417,p 0x64c5a8aa6420e21061e58841842082102),(833,p 0xc98b51544841c7922106)] ?_
  decide +kernel

theorem step146980 : Forces 13 101 11 [1,6,0,8,0,4,5,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146981 : Forces 13 101 11 [1,6,10,8,0,4,5,0,0,3,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8baa420e21061e3148)] ?_
  decide +kernel

theorem step146982 : Forces 13 101 11 [1,6,0,8,10,4,5,0,0,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x19316a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step225198 : Forces 13 101 12 [1,6,0,8,0,4,5,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225199 : Forces 13 101 12 [1,6,11,8,0,4,5,10,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step225200 : Forces 13 101 12 [1,6,0,8,11,4,5,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step225201 : Forces 13 101 12 [1,6,0,8,0,4,5,10,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step318439 : Forces 13 101 13 [1,6,0,8,0,4,5,10,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step318440 : Forces 13 101 13 [1,6,12,8,0,4,5,10,0,3,11,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step318441 : Forces 13 101 13 [1,6,0,8,12,4,5,10,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step318442 : Forces 13 101 13 [1,6,0,8,0,4,5,10,12,3,11,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step225202 : Forces 13 101 12 [1,6,0,8,0,4,5,10,0,3,11,2] [] Required := by
  refine splitGap ?_ step318439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318440⟩, True.intro⟩, step318441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146983 : Forces 13 101 11 [1,6,0,8,0,4,5,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step225198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225199⟩, True.intro⟩, step225200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225201⟩, True.intro⟩, step225202⟩, True.intro⟩
  decide +kernel

theorem step146984 : Forces 13 101 11 [1,6,0,8,0,4,5,0,10,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step225203 : Forces 13 101 12 [1,6,0,8,0,4,5,0,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step225204 : Forces 13 101 12 [1,6,11,8,0,4,5,0,0,3,10,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(714,p 0xaa2420e21061e2948),(714,p 0x4210)] ?_
  decide +kernel

theorem step225205 : Forces 13 101 12 [1,6,0,8,11,4,5,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step424212 : Forces 13 101 15 [1,6,0,8,0,4,5,11,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424213 : Forces 13 101 15 [1,6,14,8,0,4,5,11,0,3,10,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step424214 : Forces 13 101 15 [1,6,0,8,14,4,5,11,0,3,10,2] [] Required := by
  refine priced 10001 [(1667,p 0x525224318818c2),(3333,p 0xa4a418c6)] ?_
  decide +kernel

theorem step424215 : Forces 13 101 15 [1,6,0,8,0,4,5,11,14,3,10,2] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step387449 : Forces 13 101 14 [1,6,0,8,0,4,5,11,0,3,10,2] [] Required := by
  refine splitGap ?_ step424212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424213⟩, True.intro⟩, step424214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318443 : Forces 13 101 13 [1,6,0,8,0,4,5,11,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387449
  decide +kernel

theorem step225206 : Forces 13 101 12 [1,6,0,8,0,4,5,11,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318443
  decide +kernel

theorem step225207 : Forces 13 101 12 [1,6,0,8,0,4,5,0,11,3,10,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a4a0e25061e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step146985 : Forces 13 101 11 [1,6,0,8,0,4,5,0,0,3,10,2] [] Required := by
  refine splitGap ?_ step225203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225204⟩, True.intro⟩, step225205⟩, True.intro⟩, True.intro⟩, step225206⟩, step225207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85714 : Forces 13 101 10 [1,6,0,8,0,4,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146981⟩, True.intro⟩, step146982⟩, True.intro⟩, True.intro⟩, step146983⟩, step146984⟩, True.intro⟩, step146985⟩, True.intro⟩
  decide +kernel

theorem step41427 : Forces 13 101 9 [1,6,0,8,0,4,5,0,0,3,0,2] [] Required := by
  refine advance 5 7 ?_ step85714
  decide +kernel

theorem step41428 : Forces 13 101 9 [1,6,0,0,8,4,5,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step41429 : Forces 13 101 9 [1,6,0,0,0,4,5,8,0,3,0,2] [] Required := by
  refine priced 10006 [(259,p 0x64c5a8c98940c49c624c55144718838c2),(431,p 0x64c5a8c94940a49c4a4c44f24418820c2),(732,p 0x64c5a8525234924318818c2),(345,p 0x64c5a859218c6)] ?_
  decide +kernel

theorem step41430 : Forces 13 101 9 [1,6,0,0,0,4,5,0,8,3,0,2] [] Required := by
  refine priced 10007 [(74,p 0x64c5a862d264c41c620c5513c718838c2),(588,p 0x64c5a862d254a41c520c3cf2c418820c2),(588,p 0x64c5a862d24c941c420c3cd24418820c2),(368,p 0x64c5a842103c91c318818c2),(147,p 0x64c5a879218c6)] ?_
  decide +kernel

theorem step41431 : Forces 13 101 9 [1,6,0,0,0,4,5,0,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0xaa2420e34b1c318818c2),(1,p 0x2a42102c91c318818c2),(3,p 0x54842059218c6),(1,p 0x842059218c6),(2,p 0x2108162108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step18745 : Forces 13 101 8 [1,6,0,0,0,4,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41426⟩, step41427⟩, step41428⟩, True.intro⟩, True.intro⟩, step41429⟩, step41430⟩, True.intro⟩, step41431⟩, True.intro⟩
  decide +kernel

theorem step8636 : Forces 13 101 7 [1,6,0,0,0,4,5,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18745
  decide +kernel

theorem step8637 : Forces 13 101 7 [1,0,6,0,0,4,5,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18746 : Forces 13 101 8 [1,0,0,6,0,4,5,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step146986 : Forces 13 101 11 [1,7,0,6,0,4,5,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146987 : Forces 13 101 11 [1,7,10,6,0,4,5,0,0,3,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8baa420e21061e3148)] ?_
  decide +kernel

theorem step146988 : Forces 13 101 11 [1,7,0,6,10,4,5,0,0,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x19316a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step225208 : Forces 13 101 12 [1,7,0,6,0,4,5,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225209 : Forces 13 101 12 [1,7,11,6,0,4,5,10,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step225210 : Forces 13 101 12 [1,7,0,6,11,4,5,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step225211 : Forces 13 101 12 [1,7,0,6,0,4,5,10,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step318444 : Forces 13 101 13 [1,7,0,6,0,4,5,10,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step318445 : Forces 13 101 13 [1,7,12,6,0,4,5,10,0,3,11,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step318446 : Forces 13 101 13 [1,7,0,6,12,4,5,10,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step318447 : Forces 13 101 13 [1,7,0,6,0,4,5,10,12,3,11,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step225212 : Forces 13 101 12 [1,7,0,6,0,4,5,10,0,3,11,2] [] Required := by
  refine splitGap ?_ step318444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318445⟩, True.intro⟩, step318446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146989 : Forces 13 101 11 [1,7,0,6,0,4,5,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step225208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225209⟩, True.intro⟩, step225210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225211⟩, True.intro⟩, step225212⟩, True.intro⟩
  decide +kernel

theorem step146990 : Forces 13 101 11 [1,7,0,6,0,4,5,0,10,3,0,2] [] Required := by
  refine priced 10006 [(100,p 0x3262d4316932620e31062a49483c718838c2),(74,p 0x3262d4316932620e31062a414834418820c2),(523,p 0x3262d431692a4a0e21061e394824418820c2),(273,p 0x3262d43169264a0e21061e314824418820c2),(523,p 0x3262d4316926420e21061e314824418820c2)] ?_
  decide +kernel

theorem step225213 : Forces 13 101 12 [1,7,0,6,0,4,5,0,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step225214 : Forces 13 101 12 [1,7,11,6,0,4,5,0,0,3,10,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(714,p 0xaa2420e21061e2948),(714,p 0x4210)] ?_
  decide +kernel

theorem step225215 : Forces 13 101 12 [1,7,0,6,11,4,5,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step424216 : Forces 13 101 15 [1,7,0,6,0,4,5,11,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424217 : Forces 13 101 15 [1,7,14,6,0,4,5,11,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step424218 : Forces 13 101 15 [1,7,0,6,14,4,5,11,0,3,10,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step424219 : Forces 13 101 15 [1,7,0,6,0,4,5,11,14,3,10,2] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step387450 : Forces 13 101 14 [1,7,0,6,0,4,5,11,0,3,10,2] [] Required := by
  refine splitGap ?_ step424216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424217⟩, True.intro⟩, step424218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318448 : Forces 13 101 13 [1,7,0,6,0,4,5,11,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387450
  decide +kernel

theorem step225216 : Forces 13 101 12 [1,7,0,6,0,4,5,11,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318448
  decide +kernel

theorem step225217 : Forces 13 101 12 [1,7,0,6,0,4,5,0,11,3,10,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a4a0e25061e394824418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step146991 : Forces 13 101 11 [1,7,0,6,0,4,5,0,0,3,10,2] [] Required := by
  refine splitGap ?_ step225213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225214⟩, True.intro⟩, step225215⟩, True.intro⟩, True.intro⟩, step225216⟩, step225217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85715 : Forces 13 101 10 [1,7,0,6,0,4,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146987⟩, True.intro⟩, step146988⟩, True.intro⟩, True.intro⟩, step146989⟩, step146990⟩, True.intro⟩, step146991⟩, True.intro⟩
  decide +kernel

theorem step41432 : Forces 13 101 9 [1,7,0,6,0,4,5,0,0,3,0,2] [] Required := by
  refine advance 5 7 ?_ step85715
  decide +kernel

theorem step18747 : Forces 13 101 8 [1,7,0,6,0,4,5,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41432
  decide +kernel

theorem step18748 : Forces 13 101 8 [1,0,7,6,0,4,5,0,0,3,0,2] [] Required := by
  refine priced 10002 [(469,p 0x64c5a8cb2520e29062239481ca3162882),(104,p 0x64c5a8caa4a0e21061e394818a3122082),(417,p 0x3262d4653250710830f18a4122082),(104,p 0x3262d4653210710830f18a4122082),(312,p 0x3262d4551210710830d14a4122082),(313,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step18749 : Forces 13 101 8 [1,0,0,6,7,4,5,0,0,3,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step18750 : Forces 13 101 8 [1,0,0,6,0,4,5,7,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18751 : Forces 13 101 8 [1,0,0,6,0,4,5,0,7,3,0,2] [] Required := by
  refine priced 9999 [(244,p 0x64c5a862d264a41c520c4472905922082),(976,p 0x64c5a862d254941c420c3c72905922082),(243,p 0x64c5a862d24c941c420c3c62904922082)] ?_
  decide +kernel

theorem step18752 : Forces 13 101 8 [1,0,0,6,0,4,5,0,0,3,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step8638 : Forces 13 101 7 [1,0,0,6,0,4,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18747⟩, step18748⟩, True.intro⟩, step18749⟩, True.intro⟩, True.intro⟩, step18750⟩, step18751⟩, True.intro⟩, step18752⟩, True.intro⟩
  decide +kernel

theorem step8639 : Forces 13 101 7 [1,0,0,0,6,4,5,0,0,3,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step8640 : Forces 13 101 7 [1,0,0,0,0,4,5,6,0,3,0,2] [] Required := by
  refine priced 10003 [(380,p 0xc98b519312818938c498aa289e3882),(316,p 0xc98b519292814938a49889a4922082),(380,p 0x64c5a859248e1882),(127,p 0x64c5a859238a1082),(379,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step8641 : Forces 13 101 7 [1,0,0,0,0,4,5,0,6,3,0,2] [] Required := by
  refine collision 5 7 8 10 9 ?_
  decide +kernel

theorem step8642 : Forces 13 101 7 [1,0,0,0,0,4,5,0,0,3,6,2] [] Required := by
  refine collision 5 7 9 11 9 ?_
  decide +kernel

theorem step3277 : Forces 13 101 6 [1,0,0,0,0,4,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8636⟩, step8637⟩, step8638⟩, step8639⟩, True.intro⟩, True.intro⟩, step8640⟩, step8641⟩, True.intro⟩, step8642⟩, True.intro⟩
  decide +kernel

theorem step8643 : Forces 13 101 7 [1,0,0,0,0,4,0,5,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

end Pure13L101
