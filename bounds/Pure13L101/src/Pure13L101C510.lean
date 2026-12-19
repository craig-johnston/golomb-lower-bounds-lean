import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6296 : Forces 13 101 7 [1,0,0,0,4,5,0,0,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step29239 : Forces 13 101 9 [1,6,0,0,4,5,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step29240 : Forces 13 101 9 [1,6,8,0,4,5,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(571,p 0x64c5a8cb2a94730839478c41862083102),(143,p 0x64c5a8caa890730739468c41852082902),(715,p 0x3262d45514473982108),(428,p 0x3262d45513c73982108)] ?_
  decide +kernel

theorem step29241 : Forces 13 101 9 [1,6,0,8,4,5,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step29242 : Forces 13 101 9 [1,6,0,0,4,5,8,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step115008 : Forces 13 101 11 [1,6,0,0,4,5,0,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115009 : Forces 13 101 11 [1,6,10,0,4,5,0,8,0,2,0,3] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a94730839478c41862083102),(333,p 0xc98b50a4a488e73073942908),(667,p 0x64c5a852523c73982108)] ?_
  decide +kernel

theorem step115010 : Forces 13 101 11 [1,6,0,10,4,5,0,8,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step115011 : Forces 13 101 11 [1,6,0,0,4,5,10,8,0,2,0,3] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a0624e29261292913c618830c2),(1053,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step115012 : Forces 13 101 11 [1,6,0,0,4,5,0,8,10,2,0,3] [] Required := by
  refine priced 10002 [(75,p 0x3262d4316918b41524e610728f34518828c2),(298,p 0x3262d4316918b41524e610728f2c518828c2),(75,p 0x3262d4316918b41324e610728f2c518828c2),(74,p 0x3262d4316918b41320e610728f2c518828c2),(299,p 0x3262d4316918b41320e610728d2c518828c2),(75,p 0x19316a18b49120e610728d2c518818c2),(149,p 0xc98b5111ce60e728d1c318818c2),(373,p 0xc98b5111ce60e728b1c318818c2),(149,p 0x64c5a878e730b1c318818c2),(75,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step182854 : Forces 13 101 12 [1,6,0,0,4,5,0,8,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step182855 : Forces 13 101 12 [1,6,11,0,4,5,0,8,0,2,10,3] [] Required := by
  refine priced 2 [(1,p 0x52523c73982908)] ?_
  decide +kernel

theorem step182856 : Forces 13 101 12 [1,6,0,11,4,5,0,8,0,2,10,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step182857 : Forces 13 101 12 [1,6,0,0,4,5,11,8,0,2,10,3] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x25291218c6),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step182858 : Forces 13 101 12 [1,6,0,0,4,5,0,8,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step115013 : Forces 13 101 11 [1,6,0,0,4,5,0,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step182854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182855⟩, step182856⟩, True.intro⟩, True.intro⟩, step182857⟩, True.intro⟩, step182858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62213 : Forces 13 101 10 [1,6,0,0,4,5,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step115008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115009⟩, step115010⟩, True.intro⟩, True.intro⟩, step115011⟩, True.intro⟩, step115012⟩, True.intro⟩, step115013⟩, True.intro⟩
  decide +kernel

theorem step29243 : Forces 13 101 9 [1,6,0,0,4,5,0,8,0,2,0,3] [] Required := by
  refine advance 4 6 ?_ step62213
  decide +kernel

theorem step29244 : Forces 13 101 9 [1,6,0,0,4,5,0,0,8,2,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step29245 : Forces 13 101 9 [1,6,0,0,4,5,0,0,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x2a88e738b1c318818c2),(2,p 0x5511ce71618c6),(2,p 0x5511ce71218c6),(2,p 0x111ce71218c6),(1,p 0x44739c18c6),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step13410 : Forces 13 101 8 [1,6,0,0,4,5,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29240⟩, step29241⟩, True.intro⟩, True.intro⟩, step29242⟩, step29243⟩, step29244⟩, True.intro⟩, step29245⟩, True.intro⟩
  decide +kernel

theorem step6297 : Forces 13 101 7 [1,6,0,0,4,5,0,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13410
  decide +kernel

theorem step6298 : Forces 13 101 7 [1,0,6,0,4,5,0,0,0,2,0,3] [] Required := by
  refine priced 10004 [(267,p 0xc98b51965528e610728f18831a3082),(333,p 0xc98b51955120e610728d1883122082),(400,p 0xc98b51955120e610728d14830e1882),(267,p 0xc98b51755120e610728d14830e1882),(533,p 0x19316a2a89e39cc10840e1882),(267,p 0x21080a1082)] ?_
  decide +kernel

theorem step6299 : Forces 13 101 7 [1,0,0,6,4,5,0,0,0,2,0,3] [] Required := by
  refine priced 125 [(9,p 0xc98b51965524e610728839079a3082),(1,p 0xc98b5194511ce60e728739048a1082),(5,p 0x3262d46513c739838a1082),(1,p 0x3262d45513c739838a1082)] ?_
  decide +kernel

theorem step6300 : Forces 13 101 7 [1,0,0,0,4,5,6,0,0,2,0,3] [] Required := by
  refine priced 10002 [(182,p 0xc98b51964c41c620c2d052279e3882),(287,p 0xc98b51964b41c520c25052279e3882),(397,p 0x3262d455321071a38e1882),(14,p 0xc98b51521081a38e1882),(398,p 0xc98b51521081638e1882),(43,p 0x3262d454842038e1882),(14,p 0x3262d454842038a1082),(397,p 0x3262d44c842038a1082)] ?_
  decide +kernel

theorem step6301 : Forces 13 101 7 [1,0,0,0,4,5,0,6,0,2,0,3] [] Required := by
  refine priced 10000 [(488,p 0xc98b51931282a49cc20e51e69a3082),(244,p 0xc98b51929282241cc20e51a58e1882),(366,p 0xc98b51929282241cc20e51a48e1882),(243,p 0xc98b51529282241cc20e51a48e1882),(488,p 0x64b5a838a1082)] ?_
  decide +kernel

theorem step6302 : Forces 13 101 7 [1,0,0,0,4,5,0,0,6,2,0,3] [] Required := by
  refine priced 10007 [(455,p 0xc98b50c5a4cb251cc28e51e79a3082),(909,p 0xc98b50c5a4a9e39cc1ce51a48e1882)] ?_
  decide +kernel

theorem step6303 : Forces 13 101 7 [1,0,0,0,4,5,0,0,0,2,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step2453 : Forces 13 101 6 [1,0,0,0,4,5,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step6296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6297⟩, step6298⟩, step6299⟩, True.intro⟩, True.intro⟩, step6300⟩, step6301⟩, step6302⟩, True.intro⟩, step6303⟩, True.intro⟩
  decide +kernel

theorem step2454 : Forces 13 101 6 [1,0,0,0,4,0,5,0,0,2,0,3] [] Required := by
  refine priced 10001 [(278,p 0x19316a32c98839120c51e5962882),(555,p 0x19316a32b94839120c51e5962882),(834,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step6304 : Forces 13 101 7 [1,0,0,0,4,0,0,5,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step29246 : Forces 13 101 9 [1,6,0,0,4,0,0,5,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62214 : Forces 13 101 10 [1,6,8,0,4,0,0,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step62215 : Forces 13 101 10 [1,6,8,9,4,0,0,5,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step115014 : Forces 13 101 11 [1,6,8,0,4,9,0,5,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115015 : Forces 13 101 11 [1,6,8,10,4,9,0,5,0,2,0,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step115016 : Forces 13 101 11 [1,6,8,0,4,9,10,5,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step115017 : Forces 13 101 11 [1,6,8,0,4,9,0,5,10,2,0,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115018 : Forces 13 101 11 [1,6,8,0,4,9,0,5,0,2,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step62216 : Forces 13 101 10 [1,6,8,0,4,9,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step115014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115015⟩, True.intro⟩, True.intro⟩, step115016⟩, True.intro⟩, step115017⟩, True.intro⟩, step115018⟩, True.intro⟩
  decide +kernel

theorem step62217 : Forces 13 101 10 [1,6,8,0,4,0,9,5,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step62218 : Forces 13 101 10 [1,6,8,0,4,0,0,5,9,2,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step62219 : Forces 13 101 10 [1,6,8,0,4,0,0,5,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step29247 : Forces 13 101 9 [1,6,8,0,4,0,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62215⟩, True.intro⟩, step62216⟩, step62217⟩, True.intro⟩, step62218⟩, True.intro⟩, step62219⟩, True.intro⟩
  decide +kernel

theorem step29248 : Forces 13 101 9 [1,6,0,8,4,0,0,5,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62220 : Forces 13 101 10 [1,6,0,0,4,8,0,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115019 : Forces 13 101 11 [1,6,9,0,4,8,0,5,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115020 : Forces 13 101 11 [1,6,9,10,4,8,0,5,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115021 : Forces 13 101 11 [1,6,9,0,4,8,10,5,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step115022 : Forces 13 101 11 [1,6,9,0,4,8,0,5,10,2,0,3] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step115023 : Forces 13 101 11 [1,6,9,0,4,8,0,5,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step62221 : Forces 13 101 10 [1,6,9,0,4,8,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step115019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115020⟩, True.intro⟩, True.intro⟩, step115021⟩, True.intro⟩, step115022⟩, True.intro⟩, step115023⟩, True.intro⟩
  decide +kernel

theorem step62222 : Forces 13 101 10 [1,6,0,9,4,8,0,5,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62223 : Forces 13 101 10 [1,6,0,0,4,8,9,5,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62224 : Forces 13 101 10 [1,6,0,0,4,8,0,5,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step62225 : Forces 13 101 10 [1,6,0,0,4,8,0,5,0,2,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step29249 : Forces 13 101 9 [1,6,0,0,4,8,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62221⟩, step62222⟩, True.intro⟩, True.intro⟩, step62223⟩, True.intro⟩, step62224⟩, True.intro⟩, step62225⟩, True.intro⟩
  decide +kernel

theorem step62226 : Forces 13 101 10 [1,6,0,0,4,0,8,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62227 : Forces 13 101 10 [1,6,9,0,4,0,8,5,0,2,0,3] [] Required := by
  refine priced 10001 [(811,p 0x3262d464b4a0524e44831468a41852082902),(540,p 0x64c5a8a9494111cc5162106),(541,p 0x64c5a84a523c63142908)] ?_
  decide +kernel

theorem step62228 : Forces 13 101 10 [1,6,0,9,4,0,8,5,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step62229 : Forces 13 101 10 [1,6,0,0,4,9,8,5,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step62230 : Forces 13 101 10 [1,6,0,0,4,0,8,5,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step115024 : Forces 13 101 11 [1,6,0,0,4,0,8,5,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115025 : Forces 13 101 11 [1,6,10,0,4,0,8,5,0,2,9,3] [] Required := by
  refine priced 9999 [(833,p 0x64c4a0524e44831468a41852082902),(417,p 0x4a523463142908),(1250,p 0x4a523463142108),(417,p 0x3463142108)] ?_
  decide +kernel

theorem step115026 : Forces 13 101 11 [1,6,0,10,4,0,8,5,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step115027 : Forces 13 101 11 [1,6,0,0,4,10,8,5,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step115028 : Forces 13 101 11 [1,6,0,0,4,0,8,5,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62231 : Forces 13 101 10 [1,6,0,0,4,0,8,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step115024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115025⟩, step115026⟩, True.intro⟩, step115027⟩, True.intro⟩, True.intro⟩, step115028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29250 : Forces 13 101 9 [1,6,0,0,4,0,8,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62227⟩, step62228⟩, True.intro⟩, step62229⟩, True.intro⟩, True.intro⟩, step62230⟩, True.intro⟩, step62231⟩, True.intro⟩
  decide +kernel

theorem step29251 : Forces 13 101 9 [1,6,0,0,4,0,0,5,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62232 : Forces 13 101 10 [1,6,0,0,4,0,0,5,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62233 : Forces 13 101 10 [1,6,9,0,4,0,0,5,0,2,8,3] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(556,p 0xa9294113463142108),(1111,p 0x113463142108)] ?_
  decide +kernel

theorem step62234 : Forces 13 101 10 [1,6,0,9,4,0,0,5,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step62235 : Forces 13 101 10 [1,6,0,0,4,9,0,5,0,2,8,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step270614 : Forces 13 101 13 [1,6,0,0,4,0,9,5,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step270615 : Forces 13 101 13 [1,6,12,0,4,0,9,5,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step270616 : Forces 13 101 13 [1,6,0,12,4,0,9,5,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step270617 : Forces 13 101 13 [1,6,0,0,4,12,9,5,0,2,8,3] [] Required := by
  refine priced 10006 [(455,p 0x326250312714931134518828c2),(909,p 0xa94940b1c318818c2),(2727,p 0x1218c6)] ?_
  decide +kernel

theorem step270618 : Forces 13 101 13 [1,6,0,0,4,0,9,5,12,2,8,3] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step182859 : Forces 13 101 12 [1,6,0,0,4,0,9,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step270614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270615⟩, step270616⟩, True.intro⟩, step270617⟩, True.intro⟩, True.intro⟩, step270618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115029 : Forces 13 101 11 [1,6,0,0,4,0,9,5,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182859
  decide +kernel

theorem step62236 : Forces 13 101 10 [1,6,0,0,4,0,9,5,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115029
  decide +kernel

theorem step62237 : Forces 13 101 10 [1,6,0,0,4,0,0,5,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29252 : Forces 13 101 9 [1,6,0,0,4,0,0,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step62232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62233⟩, step62234⟩, True.intro⟩, step62235⟩, step62236⟩, True.intro⟩, step62237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13411 : Forces 13 101 8 [1,6,0,0,4,0,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step29246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29247⟩, step29248⟩, True.intro⟩, step29249⟩, step29250⟩, True.intro⟩, step29251⟩, True.intro⟩, step29252⟩, True.intro⟩
  decide +kernel

theorem step6305 : Forces 13 101 7 [1,6,0,0,4,0,0,5,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13411
  decide +kernel

theorem step6306 : Forces 13 101 7 [1,0,6,0,4,0,0,5,0,2,0,3] [] Required := by
  refine priced 10000 [(781,p 0xc98b51931282a890628d1883162882),(313,p 0xc98b51529282288e628b10830e1882),(312,p 0xc98b51525282288e628b10830e1882),(313,p 0x64c5a889a318a10840e1882)] ?_
  decide +kernel

theorem step6307 : Forces 13 101 7 [1,0,0,6,4,0,0,5,0,2,0,3] [] Required := by
  refine priced 42 [(1,p 0xc98b51931282e990628831079a3082),(1,p 0xc98b51931282e89062883106962882),(1,p 0xc98b51931282a89062883106962882),(1,p 0xc98b51931282689062873105962882)] ?_
  decide +kernel

theorem step6308 : Forces 13 101 7 [1,0,0,0,4,6,0,5,0,2,0,3] [] Required := by
  refine priced 10000 [(333,p 0xc98b51931282a41cc20e51e6962882),(167,p 0xc98b51931282a41cc20e51a6962882),(667,p 0xc98b51729282241cc20e51a58e1882),(333,p 0xc98b51729282241cc1ce51a48e1882),(333,p 0x64b5a838a1082)] ?_
  decide +kernel

theorem step6309 : Forces 13 101 7 [1,0,0,0,4,0,6,5,0,2,0,3] [] Required := by
  refine priced 10000 [(833,p 0xc98b519312814939120c51e5962882),(417,p 0x64c5a8a9294111cc51638e1882),(417,p 0x19316a12948f18c51638e1882)] ?_
  decide +kernel

theorem step6310 : Forces 13 101 7 [1,0,0,0,4,0,0,5,6,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step6311 : Forces 13 101 7 [1,0,0,0,4,0,0,5,0,2,6,3] [] Required := by
  refine priced 10003 [(417,p 0x32625055120c51a6962882),(208,p 0x32625055120c51a5962882),(417,p 0x3262504d120c51a5922082),(1041,p 0x44d18c51238a1082),(209,p 0x18c60a1082)] ?_
  decide +kernel

theorem step2455 : Forces 13 101 6 [1,0,0,0,4,0,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step6304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6305⟩, step6306⟩, step6307⟩, True.intro⟩, step6308⟩, step6309⟩, True.intro⟩, step6310⟩, True.intro⟩, step6311⟩, True.intro⟩
  decide +kernel

theorem step2456 : Forces 13 101 6 [1,0,0,0,4,0,0,0,5,2,0,3] [] Required := by
  refine priced 5000 [(55,p 0x19316a18b4995d528c51e79e3882),(110,p 0x19316a18b4994d320c51e5962882),(604,p 0x19316a18b4954cf1cc51a58e1882)] ?_
  decide +kernel

theorem step2457 : Forces 13 101 6 [1,0,0,0,4,0,0,0,0,2,5,3] [] Required := by
  refine priced 10000 [(588,p 0x6595d120c51e6962882),(294,p 0x65544f1cc51a58e1882),(589,p 0x55144f18c51638e1882),(294,p 0x55144d18c51638a1082),(294,p 0x113cd18c51238a1082),(294,p 0x113c631838a1082)] ?_
  decide +kernel

theorem step2458 : Forces 13 101 6 [1,0,0,0,0,4,0,0,0,2,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594c939889e5962882),(1,p 0x3262d46534c839879a4922082),(1,p 0x3262d44d344739869638e1882)] ?_
  decide +kernel

end Pure13L101
