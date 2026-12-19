import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8611 : Forces 13 101 7 [1,0,5,0,0,4,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step41369 : Forces 13 101 9 [1,6,5,0,0,4,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step41370 : Forces 13 101 9 [1,6,5,8,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step41371 : Forces 13 101 9 [1,6,5,0,8,4,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step41372 : Forces 13 101 9 [1,6,5,0,0,4,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step85667 : Forces 13 101 10 [1,6,5,0,0,4,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85668 : Forces 13 101 10 [1,6,5,9,0,4,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step146924 : Forces 13 101 11 [1,6,5,0,9,4,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146925 : Forces 13 101 11 [1,6,5,10,9,4,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146926 : Forces 13 101 11 [1,6,5,0,9,4,10,8,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step146927 : Forces 13 101 11 [1,6,5,0,9,4,0,8,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step146928 : Forces 13 101 11 [1,6,5,0,9,4,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85669 : Forces 13 101 10 [1,6,5,0,9,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146925⟩, True.intro⟩, True.intro⟩, step146926⟩, True.intro⟩, step146927⟩, True.intro⟩, step146928⟩, True.intro⟩
  decide +kernel

theorem step85670 : Forces 13 101 10 [1,6,5,0,0,4,9,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85671 : Forces 13 101 10 [1,6,5,0,0,4,0,8,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85672 : Forces 13 101 10 [1,6,5,0,0,4,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41373 : Forces 13 101 9 [1,6,5,0,0,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85668⟩, step85669⟩, True.intro⟩, step85670⟩, True.intro⟩, step85671⟩, True.intro⟩, step85672⟩, True.intro⟩
  decide +kernel

theorem step41374 : Forces 13 101 9 [1,6,5,0,0,4,0,0,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step41375 : Forces 13 101 9 [1,6,5,0,0,4,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18693 : Forces 13 101 8 [1,6,5,0,0,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41370⟩, step41371⟩, True.intro⟩, step41372⟩, step41373⟩, step41374⟩, True.intro⟩, step41375⟩, True.intro⟩
  decide +kernel

theorem step8612 : Forces 13 101 7 [1,6,5,0,0,4,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18693
  decide +kernel

theorem step8613 : Forces 13 101 7 [1,0,5,6,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(185,p 0xc98b51965930e622414820a31a3082),(906,p 0xc98b51955120e61e314818a3122082),(205,p 0x64c5a8baa890730d14a4122082),(83,p 0x19316a2a8a241cc14a5122082),(164,p 0xc98b51545120e60e1882),(83,p 0xc98b51345120e60e1882)] ?_
  decide +kernel

theorem step18694 : Forces 13 101 8 [1,0,5,0,6,4,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step18695 : Forces 13 101 8 [1,7,5,0,6,4,0,0,0,3,0,2] [] Required := by
  refine priced 10004 [(167,p 0x64c5a8cb2a94730939478e41862083102),(500,p 0x64c5a8cb2a92730839478c41862083102),(250,p 0x64c5a8aa288e73073942108),(916,p 0x3262d45513c73982108),(917,p 0x4210)] ?_
  decide +kernel

theorem step18696 : Forces 13 101 8 [1,0,5,7,6,4,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step18697 : Forces 13 101 8 [1,0,5,0,6,4,7,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41376 : Forces 13 101 9 [1,0,5,0,6,4,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step225167 : Forces 13 101 12 [1,8,5,0,6,4,0,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step225168 : Forces 13 101 12 [1,8,5,11,6,4,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step225169 : Forces 13 101 12 [1,8,5,0,6,4,11,7,0,3,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281a2906),(1,p 0x3262d454a4a02108)] ?_
  decide +kernel

theorem step225170 : Forces 13 101 12 [1,8,5,0,6,4,0,7,11,3,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step225171 : Forces 13 101 12 [1,8,5,0,6,4,0,7,0,3,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step146929 : Forces 13 101 11 [1,8,5,0,6,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step225167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225168⟩, True.intro⟩, True.intro⟩, step225169⟩, True.intro⟩, step225170⟩, True.intro⟩, step225171⟩, True.intro⟩
  decide +kernel

theorem step85673 : Forces 13 101 10 [1,8,5,0,6,4,0,7,0,3,0,2] [] Required := by
  refine advance 4 6 ?_ step146929
  decide +kernel

theorem step41377 : Forces 13 101 9 [1,8,5,0,6,4,0,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85673
  decide +kernel

theorem step41378 : Forces 13 101 9 [1,0,5,8,6,4,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41379 : Forces 13 101 9 [1,0,5,0,6,4,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41380 : Forces 13 101 9 [1,0,5,0,6,4,0,7,8,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step41381 : Forces 13 101 9 [1,0,5,0,6,4,0,7,0,3,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step18698 : Forces 13 101 8 [1,0,5,0,6,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41377⟩, True.intro⟩, step41378⟩, True.intro⟩, True.intro⟩, step41379⟩, True.intro⟩, step41380⟩, True.intro⟩, step41381⟩, True.intro⟩
  decide +kernel

theorem step18699 : Forces 13 101 8 [1,0,5,0,6,4,0,0,7,3,0,2] [] Required := by
  refine collision 4 6 8 10 10 ?_
  decide +kernel

theorem step18700 : Forces 13 101 8 [1,0,5,0,6,4,0,0,0,3,7,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step8614 : Forces 13 101 7 [1,0,5,0,6,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18695⟩, True.intro⟩, step18696⟩, True.intro⟩, True.intro⟩, step18697⟩, step18698⟩, step18699⟩, True.intro⟩, step18700⟩, True.intro⟩
  decide +kernel

theorem step8615 : Forces 13 101 7 [1,0,5,0,0,4,6,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18701 : Forces 13 101 8 [1,0,5,0,0,4,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step85674 : Forces 13 101 10 [1,7,5,0,0,4,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85675 : Forces 13 101 10 [1,7,5,9,0,4,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85676 : Forces 13 101 10 [1,7,5,0,9,4,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step85677 : Forces 13 101 10 [1,7,5,0,0,4,9,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step85678 : Forces 13 101 10 [1,7,5,0,0,4,0,6,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85679 : Forces 13 101 10 [1,7,5,0,0,4,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41382 : Forces 13 101 9 [1,7,5,0,0,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85675⟩, step85676⟩, True.intro⟩, step85677⟩, True.intro⟩, step85678⟩, True.intro⟩, step85679⟩, True.intro⟩
  decide +kernel

theorem step18702 : Forces 13 101 8 [1,7,5,0,0,4,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41382
  decide +kernel

theorem step18703 : Forces 13 101 8 [1,0,5,7,0,4,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41383 : Forces 13 101 9 [1,0,5,0,7,4,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step146930 : Forces 13 101 11 [1,8,5,0,7,4,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146931 : Forces 13 101 11 [1,8,5,10,7,4,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146932 : Forces 13 101 11 [1,8,5,0,7,4,10,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step146933 : Forces 13 101 11 [1,8,5,0,7,4,0,6,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146934 : Forces 13 101 11 [1,8,5,0,7,4,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85680 : Forces 13 101 10 [1,8,5,0,7,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146931⟩, True.intro⟩, True.intro⟩, step146932⟩, True.intro⟩, step146933⟩, True.intro⟩, step146934⟩, True.intro⟩
  decide +kernel

theorem step41384 : Forces 13 101 9 [1,8,5,0,7,4,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85680
  decide +kernel

theorem step41385 : Forces 13 101 9 [1,0,5,8,7,4,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41386 : Forces 13 101 9 [1,0,5,0,7,4,8,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41387 : Forces 13 101 9 [1,0,5,0,7,4,0,6,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41388 : Forces 13 101 9 [1,0,5,0,7,4,0,6,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18704 : Forces 13 101 8 [1,0,5,0,7,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41384⟩, True.intro⟩, step41385⟩, True.intro⟩, True.intro⟩, step41386⟩, True.intro⟩, step41387⟩, True.intro⟩, step41388⟩, True.intro⟩
  decide +kernel

theorem step18705 : Forces 13 101 8 [1,0,5,0,0,4,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18706 : Forces 13 101 8 [1,0,5,0,0,4,0,6,7,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step18707 : Forces 13 101 8 [1,0,5,0,0,4,0,6,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x29292241cc34910830e1882)] ?_
  decide +kernel

theorem step8616 : Forces 13 101 7 [1,0,5,0,0,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18702⟩, True.intro⟩, step18703⟩, step18704⟩, True.intro⟩, step18705⟩, True.intro⟩, step18706⟩, True.intro⟩, step18707⟩, True.intro⟩
  decide +kernel

theorem step8617 : Forces 13 101 7 [1,0,5,0,0,4,0,0,6,3,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step8618 : Forces 13 101 7 [1,0,5,0,0,4,0,0,0,3,6,2] [] Required := by
  refine priced 10000 [(294,p 0x32ca641cc44d1883122082),(294,p 0x32ba241cc44d1883122082),(294,p 0x32aa241cc3cd1483122082),(294,p 0x32aa241cc3cd14830e1882),(589,p 0x2a8a241cc34910830e1882),(294,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step3274 : Forces 13 101 6 [1,0,5,0,0,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8612⟩, True.intro⟩, step8613⟩, step8614⟩, True.intro⟩, step8615⟩, step8616⟩, step8617⟩, True.intro⟩, step8618⟩, True.intro⟩
  decide +kernel

end Pure13L101
