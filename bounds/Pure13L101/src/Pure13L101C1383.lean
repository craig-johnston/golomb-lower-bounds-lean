import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8212 : Forces 13 101 7 [1,0,5,0,0,4,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39420 : Forces 13 101 9 [1,6,5,0,0,4,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step39421 : Forces 13 101 9 [1,6,5,8,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39422 : Forces 13 101 9 [1,6,5,0,8,4,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step39423 : Forces 13 101 9 [1,6,5,0,0,4,8,3,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step39424 : Forces 13 101 9 [1,6,5,0,0,4,0,3,8,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step82234 : Forces 13 101 10 [1,6,5,0,0,4,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82235 : Forces 13 101 10 [1,6,5,9,0,4,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143051 : Forces 13 101 11 [1,6,5,0,9,4,0,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143052 : Forces 13 101 11 [1,6,5,10,9,4,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143053 : Forces 13 101 11 [1,6,5,0,9,4,10,3,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step143054 : Forces 13 101 11 [1,6,5,0,9,4,0,3,10,8,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step143055 : Forces 13 101 11 [1,6,5,0,9,4,0,3,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step82236 : Forces 13 101 10 [1,6,5,0,9,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step143051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143052⟩, True.intro⟩, True.intro⟩, step143053⟩, True.intro⟩, step143054⟩, True.intro⟩, step143055⟩, True.intro⟩
  decide +kernel

theorem step82237 : Forces 13 101 10 [1,6,5,0,0,4,9,3,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step82238 : Forces 13 101 10 [1,6,5,0,0,4,0,3,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step82239 : Forces 13 101 10 [1,6,5,0,0,4,0,3,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39425 : Forces 13 101 9 [1,6,5,0,0,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step82234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82235⟩, step82236⟩, True.intro⟩, step82237⟩, True.intro⟩, step82238⟩, True.intro⟩, step82239⟩, True.intro⟩
  decide +kernel

theorem step82240 : Forces 13 101 10 [1,6,5,0,0,4,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step82241 : Forces 13 101 10 [1,6,5,9,0,4,0,3,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x65729282641cc3462902946),(1,p 0x65525282641cc3462902946)] ?_
  decide +kernel

theorem step422450 : Forces 13 101 15 [1,6,5,0,9,4,0,3,0,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step422451 : Forces 13 101 15 [1,6,5,14,9,4,0,3,0,0,8,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step422452 : Forces 13 101 15 [1,6,5,0,9,4,14,3,0,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x5532528122106)] ?_
  decide +kernel

theorem step422453 : Forces 13 101 15 [1,6,5,0,9,4,0,3,14,0,8,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c520992730939478c41862083102),(517,p 0x52944473982108)] ?_
  decide +kernel

theorem step440350 : Forces 13 101 16 [1,6,5,0,9,4,0,3,0,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440351 : Forces 13 101 16 [1,6,5,15,9,4,0,3,0,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step440352 : Forces 13 101 16 [1,6,5,0,9,4,15,3,0,14,8,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step447749 : Forces 13 101 17 [1,6,5,0,9,4,0,3,15,14,8,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447750 : Forces 13 101 17 [1,6,5,16,9,4,0,3,15,14,8,2] [] Required := by
  refine collision 0 5 8 11 37 ?_
  decide +kernel

theorem step447751 : Forces 13 101 17 [1,6,5,0,9,4,16,3,15,14,8,2] [] Required := by
  refine collision 4 7 8 10 29 ?_
  decide +kernel

theorem step440353 : Forces 13 101 16 [1,6,5,0,9,4,0,3,15,14,8,2] [] Required := by
  refine splitGap ?_ step447749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447750⟩, True.intro⟩, True.intro⟩, step447751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422454 : Forces 13 101 15 [1,6,5,0,9,4,0,3,0,14,8,2] [] Required := by
  refine splitGap ?_ step440350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440351⟩, True.intro⟩, True.intro⟩, step440352⟩, True.intro⟩, step440353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384807 : Forces 13 101 14 [1,6,5,0,9,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step422450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422451⟩, True.intro⟩, True.intro⟩, step422452⟩, True.intro⟩, step422453⟩, step422454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314341 : Forces 13 101 13 [1,6,5,0,9,4,0,3,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step384807
  decide +kernel

theorem step221052 : Forces 13 101 12 [1,6,5,0,9,4,0,3,0,0,8,2] [] Required := by
  refine advance 0 3 ?_ step314341
  decide +kernel

theorem step143056 : Forces 13 101 11 [1,6,5,0,9,4,0,3,0,0,8,2] [] Required := by
  refine advance 1 3 ?_ step221052
  decide +kernel

theorem step82242 : Forces 13 101 10 [1,6,5,0,9,4,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143056
  decide +kernel

theorem step82243 : Forces 13 101 10 [1,6,5,0,0,4,9,3,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step82244 : Forces 13 101 10 [1,6,5,0,0,4,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step82245 : Forces 13 101 10 [1,6,5,0,0,4,0,3,0,9,8,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106),(2857,p 0x294a)] ?_
  decide +kernel

theorem step39426 : Forces 13 101 9 [1,6,5,0,0,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step82240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82241⟩, step82242⟩, True.intro⟩, step82243⟩, True.intro⟩, step82244⟩, step82245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17722 : Forces 13 101 8 [1,6,5,0,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39421⟩, step39422⟩, True.intro⟩, step39423⟩, True.intro⟩, step39424⟩, step39425⟩, step39426⟩, True.intro⟩
  decide +kernel

theorem step8213 : Forces 13 101 7 [1,6,5,0,0,4,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17722
  decide +kernel

theorem step8214 : Forces 13 101 7 [1,0,5,6,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step17723 : Forces 13 101 8 [1,0,5,0,6,4,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step17724 : Forces 13 101 8 [1,7,5,0,6,4,0,3,0,0,0,2] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a94730939488e41862083102),(666,p 0x6554c94a039ce),(1334,p 0x325294),(666,p 0x2e5294)] ?_
  decide +kernel

theorem step17725 : Forces 13 101 8 [1,0,5,7,6,4,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step17726 : Forces 13 101 8 [1,0,5,0,6,4,7,3,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step17727 : Forces 13 101 8 [1,0,5,0,6,4,0,3,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 10 ?_
  decide +kernel

theorem step39427 : Forces 13 101 9 [1,0,5,0,6,4,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39428 : Forces 13 101 9 [1,8,5,0,6,4,0,3,0,7,0,2] [] Required := by
  refine priced 9998 [(595,p 0x3262d464c4a0a94730939488c41862083102),(119,p 0x3262d464c4a0a92730839468c41852082902),(238,p 0x3262d454a4a089073073942908),(3334,p 0x5ad6)] ?_
  decide +kernel

theorem step39429 : Forces 13 101 9 [1,0,5,8,6,4,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39430 : Forces 13 101 9 [1,0,5,0,6,4,8,3,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39431 : Forces 13 101 9 [1,0,5,0,6,4,0,3,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step39432 : Forces 13 101 9 [1,0,5,0,6,4,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step17728 : Forces 13 101 8 [1,0,5,0,6,4,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39428⟩, True.intro⟩, step39429⟩, True.intro⟩, True.intro⟩, step39430⟩, True.intro⟩, step39431⟩, True.intro⟩, step39432⟩, True.intro⟩
  decide +kernel

theorem step39433 : Forces 13 101 9 [1,0,5,0,6,4,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step39434 : Forces 13 101 9 [1,8,5,0,6,4,0,3,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39435 : Forces 13 101 9 [1,0,5,8,6,4,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step39436 : Forces 13 101 9 [1,0,5,0,6,4,8,3,0,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xcb24a50252712930f1883122082),(834,p 0x32a92940910830e1882),(416,p 0xc94948910830e1882),(834,p 0x4a52)] ?_
  decide +kernel

theorem step39437 : Forces 13 101 9 [1,0,5,0,6,4,0,3,8,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a41724e612728d1883162882),(2,p 0x19314918a41324e610728d1883162882),(1,p 0x20e70e1882)] ?_
  decide +kernel

theorem step221053 : Forces 13 101 12 [1,0,5,0,6,4,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step221054 : Forces 13 101 12 [1,11,5,0,6,4,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step221055 : Forces 13 101 12 [1,0,5,11,6,4,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step221056 : Forces 13 101 12 [1,0,5,0,6,4,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step221057 : Forces 13 101 12 [1,0,5,0,6,4,0,3,11,8,7,2] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step143057 : Forces 13 101 11 [1,0,5,0,6,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step221053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221054⟩, True.intro⟩, step221055⟩, True.intro⟩, True.intro⟩, step221056⟩, True.intro⟩, step221057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82246 : Forces 13 101 10 [1,0,5,0,6,4,0,3,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step143057
  decide +kernel

theorem step39438 : Forces 13 101 9 [1,0,5,0,6,4,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step82246
  decide +kernel

theorem step17729 : Forces 13 101 8 [1,0,5,0,6,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step39433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39434⟩, True.intro⟩, step39435⟩, True.intro⟩, True.intro⟩, step39436⟩, True.intro⟩, step39437⟩, step39438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8215 : Forces 13 101 7 [1,0,5,0,6,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17724⟩, True.intro⟩, step17725⟩, True.intro⟩, True.intro⟩, step17726⟩, True.intro⟩, step17727⟩, step17728⟩, step17729⟩, True.intro⟩
  decide +kernel

theorem step8216 : Forces 13 101 7 [1,0,5,0,0,4,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step8217 : Forces 13 101 7 [1,0,5,0,0,4,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step17730 : Forces 13 101 8 [1,0,5,0,0,4,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82247 : Forces 13 101 10 [1,7,5,0,0,4,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82248 : Forces 13 101 10 [1,7,5,9,0,4,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82249 : Forces 13 101 10 [1,7,5,0,9,4,0,3,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step82250 : Forces 13 101 10 [1,7,5,0,0,4,9,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82251 : Forces 13 101 10 [1,7,5,0,0,4,0,3,9,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step143058 : Forces 13 101 11 [1,7,5,0,0,4,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step143059 : Forces 13 101 11 [1,7,5,10,0,4,0,3,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step447752 : Forces 13 101 17 [1,7,5,0,10,4,0,3,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450738 : Forces 13 101 19 [1,7,5,16,10,4,0,3,0,6,9,2] [18] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450739 : Forces 13 101 19 [1,7,5,16,10,4,18,3,0,6,9,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step450740 : Forces 13 101 19 [1,7,5,16,10,4,0,3,18,6,9,2] [] Required := by
  refine collision 2 6 8 12 35 ?_
  decide +kernel

theorem step450103 : Forces 13 101 18 [1,7,5,16,10,4,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step450738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450739⟩, True.intro⟩, step450740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447753 : Forces 13 101 17 [1,7,5,16,10,4,0,3,0,6,9,2] [] Required := by
  refine advance 9 12 ?_ step450103
  decide +kernel

theorem step447754 : Forces 13 101 17 [1,7,5,0,10,4,16,3,0,6,9,2] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step447755 : Forces 13 101 17 [1,7,5,0,10,4,0,3,16,6,9,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step440354 : Forces 13 101 16 [1,7,5,0,10,4,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step447752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447753⟩, True.intro⟩, True.intro⟩, step447754⟩, True.intro⟩, step447755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422455 : Forces 13 101 15 [1,7,5,0,10,4,0,3,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step440354
  decide +kernel

theorem step384808 : Forces 13 101 14 [1,7,5,0,10,4,0,3,0,6,9,2] [] Required := by
  refine advance 4 6 ?_ step422455
  decide +kernel

theorem step314342 : Forces 13 101 13 [1,7,5,0,10,4,0,3,0,6,9,2] [] Required := by
  refine advance 0 3 ?_ step384808
  decide +kernel

theorem step221058 : Forces 13 101 12 [1,7,5,0,10,4,0,3,0,6,9,2] [] Required := by
  refine advance 1 3 ?_ step314342
  decide +kernel

theorem step143060 : Forces 13 101 11 [1,7,5,0,10,4,0,3,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step221058
  decide +kernel

theorem step143061 : Forces 13 101 11 [1,7,5,0,0,4,10,3,0,6,9,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step143062 : Forces 13 101 11 [1,7,5,0,0,4,0,3,10,6,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step82252 : Forces 13 101 10 [1,7,5,0,0,4,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step143058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143059⟩, step143060⟩, True.intro⟩, step143061⟩, True.intro⟩, step143062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39439 : Forces 13 101 9 [1,7,5,0,0,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step82247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82248⟩, step82249⟩, True.intro⟩, step82250⟩, True.intro⟩, step82251⟩, True.intro⟩, step82252⟩, True.intro⟩
  decide +kernel

theorem step17731 : Forces 13 101 8 [1,7,5,0,0,4,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step39439
  decide +kernel

theorem step17732 : Forces 13 101 8 [1,0,5,7,0,4,0,3,0,6,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39440 : Forces 13 101 9 [1,0,5,0,7,4,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step143063 : Forces 13 101 11 [1,8,5,0,7,4,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143064 : Forces 13 101 11 [1,8,5,10,7,4,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143065 : Forces 13 101 11 [1,8,5,0,7,4,10,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step143066 : Forces 13 101 11 [1,8,5,0,7,4,0,3,10,6,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step440355 : Forces 13 101 16 [1,8,5,0,7,4,0,3,0,6,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440356 : Forces 13 101 16 [1,8,5,15,7,4,0,3,0,6,10,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca)] ?_
  decide +kernel

theorem step440357 : Forces 13 101 16 [1,8,5,0,7,4,15,3,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step440358 : Forces 13 101 16 [1,8,5,0,7,4,0,3,15,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step422456 : Forces 13 101 15 [1,8,5,0,7,4,0,3,0,6,10,2] [] Required := by
  refine splitGap ?_ step440355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440356⟩, True.intro⟩, True.intro⟩, step440357⟩, True.intro⟩, step440358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384809 : Forces 13 101 14 [1,8,5,0,7,4,0,3,0,6,10,2] [] Required := by
  refine advance 0 3 ?_ step422456
  decide +kernel

theorem step314343 : Forces 13 101 13 [1,8,5,0,7,4,0,3,0,6,10,2] [] Required := by
  refine advance 1 3 ?_ step384809
  decide +kernel

theorem step221059 : Forces 13 101 12 [1,8,5,0,7,4,0,3,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step314343
  decide +kernel

theorem step143067 : Forces 13 101 11 [1,8,5,0,7,4,0,3,0,6,10,2] [] Required := by
  refine advance 4 6 ?_ step221059
  decide +kernel

theorem step82253 : Forces 13 101 10 [1,8,5,0,7,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step143063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143064⟩, True.intro⟩, True.intro⟩, step143065⟩, True.intro⟩, step143066⟩, True.intro⟩, step143067⟩, True.intro⟩
  decide +kernel

theorem step39441 : Forces 13 101 9 [1,8,5,0,7,4,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step82253
  decide +kernel

theorem step39442 : Forces 13 101 9 [1,0,5,8,7,4,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39443 : Forces 13 101 9 [1,0,5,0,7,4,8,3,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39444 : Forces 13 101 9 [1,0,5,0,7,4,0,3,8,6,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82254 : Forces 13 101 10 [1,0,5,0,7,4,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82255 : Forces 13 101 10 [1,9,5,0,7,4,0,3,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82256 : Forces 13 101 10 [1,0,5,9,7,4,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step82257 : Forces 13 101 10 [1,0,5,0,7,4,9,3,0,6,8,2] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step82258 : Forces 13 101 10 [1,0,5,0,7,4,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step39445 : Forces 13 101 9 [1,0,5,0,7,4,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step82254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82255⟩, True.intro⟩, step82256⟩, True.intro⟩, True.intro⟩, step82257⟩, True.intro⟩, step82258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17733 : Forces 13 101 8 [1,0,5,0,7,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step39440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39441⟩, True.intro⟩, step39442⟩, True.intro⟩, True.intro⟩, step39443⟩, True.intro⟩, step39444⟩, True.intro⟩, step39445⟩, True.intro⟩
  decide +kernel

theorem step17734 : Forces 13 101 8 [1,0,5,0,0,4,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17735 : Forces 13 101 8 [1,0,5,0,0,4,0,3,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step39446 : Forces 13 101 9 [1,0,5,0,0,4,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39447 : Forces 13 101 9 [1,8,5,0,0,4,0,3,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39448 : Forces 13 101 9 [1,0,5,8,0,4,0,3,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step143068 : Forces 13 101 11 [1,0,5,0,8,4,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143069 : Forces 13 101 11 [1,10,5,0,8,4,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step143070 : Forces 13 101 11 [1,0,5,10,8,4,0,3,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step143071 : Forces 13 101 11 [1,0,5,0,8,4,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143072 : Forces 13 101 11 [1,0,5,0,8,4,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82259 : Forces 13 101 10 [1,0,5,0,8,4,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step143068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143069⟩, True.intro⟩, step143070⟩, True.intro⟩, True.intro⟩, step143071⟩, True.intro⟩, step143072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39449 : Forces 13 101 9 [1,0,5,0,8,4,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step82259
  decide +kernel

theorem step39450 : Forces 13 101 9 [1,0,5,0,0,4,8,3,0,6,7,2] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step39451 : Forces 13 101 9 [1,0,5,0,0,4,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step17736 : Forces 13 101 8 [1,0,5,0,0,4,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step39446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39447⟩, True.intro⟩, step39448⟩, step39449⟩, True.intro⟩, step39450⟩, True.intro⟩, step39451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8218 : Forces 13 101 7 [1,0,5,0,0,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17731⟩, True.intro⟩, step17732⟩, step17733⟩, True.intro⟩, step17734⟩, True.intro⟩, step17735⟩, True.intro⟩, step17736⟩, True.intro⟩
  decide +kernel

theorem step17737 : Forces 13 101 8 [1,0,5,0,0,4,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step17738 : Forces 13 101 8 [1,7,5,0,0,4,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17739 : Forces 13 101 8 [1,0,5,7,0,4,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(85,p 0x32c98941728e622414820a31a3082),(593,p 0x32c98941324e622314818a3122082),(254,p 0x32a94941320e61a314814a3122082),(43,p 0x32a94941120e61a314814a3122082),(254,p 0x32a92941120e61a314814a3122082),(381,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step82260 : Forces 13 101 10 [1,0,5,0,7,4,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step314344 : Forces 13 101 13 [1,9,5,0,7,4,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314345 : Forces 13 101 13 [1,9,5,12,7,4,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314346 : Forces 13 101 13 [1,9,5,0,7,4,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step314347 : Forces 13 101 13 [1,9,5,0,7,4,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step384810 : Forces 13 101 14 [1,9,5,0,7,4,0,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384811 : Forces 13 101 14 [1,9,5,13,7,4,0,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step384812 : Forces 13 101 14 [1,9,5,0,7,4,13,3,0,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step450104 : Forces 13 101 18 [1,9,5,0,7,4,0,3,13,12,6,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450105 : Forces 13 101 18 [1,9,5,17,7,4,0,3,13,12,6,2] [] Required := by
  refine collision 2 6 8 12 33 ?_
  decide +kernel

theorem step450106 : Forces 13 101 18 [1,9,5,0,7,4,17,3,13,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step447756 : Forces 13 101 17 [1,9,5,0,7,4,0,3,13,12,6,2] [] Required := by
  refine splitGap ?_ step450104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450105⟩, True.intro⟩, True.intro⟩, step450106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440359 : Forces 13 101 16 [1,9,5,0,7,4,0,3,13,12,6,2] [] Required := by
  refine advance 7 9 ?_ step447756
  decide +kernel

theorem step422457 : Forces 13 101 15 [1,9,5,0,7,4,0,3,13,12,6,2] [] Required := by
  refine advance 0 3 ?_ step440359
  decide +kernel

theorem step384813 : Forces 13 101 14 [1,9,5,0,7,4,0,3,13,12,6,2] [] Required := by
  refine advance 1 3 ?_ step422457
  decide +kernel

theorem step314348 : Forces 13 101 13 [1,9,5,0,7,4,0,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384811⟩, True.intro⟩, True.intro⟩, step384812⟩, True.intro⟩, step384813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221060 : Forces 13 101 12 [1,9,5,0,7,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step314344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314345⟩, True.intro⟩, True.intro⟩, step314346⟩, True.intro⟩, step314347⟩, step314348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143073 : Forces 13 101 11 [1,9,5,0,7,4,0,3,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step221060
  decide +kernel

theorem step82261 : Forces 13 101 10 [1,9,5,0,7,4,0,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step143073
  decide +kernel

theorem step82262 : Forces 13 101 10 [1,0,5,9,7,4,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82263 : Forces 13 101 10 [1,0,5,0,7,4,9,3,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step82264 : Forces 13 101 10 [1,0,5,0,7,4,0,3,9,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step143074 : Forces 13 101 11 [1,0,5,0,7,4,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143075 : Forces 13 101 11 [1,10,5,0,7,4,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step143076 : Forces 13 101 11 [1,0,5,10,7,4,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step143077 : Forces 13 101 11 [1,0,5,0,7,4,10,3,0,9,6,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step143078 : Forces 13 101 11 [1,0,5,0,7,4,0,3,10,9,6,2] [] Required := by
  refine priced 50 [(1,p 0x1524e612729118831a3082),(2,p 0x1320e610728d1883122082),(4,p 0x1120e610728d14830e1882)] ?_
  decide +kernel

theorem step82265 : Forces 13 101 10 [1,0,5,0,7,4,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step143074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143075⟩, True.intro⟩, step143076⟩, True.intro⟩, True.intro⟩, step143077⟩, True.intro⟩, step143078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39452 : Forces 13 101 9 [1,0,5,0,7,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step82260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82261⟩, True.intro⟩, step82262⟩, True.intro⟩, True.intro⟩, step82263⟩, True.intro⟩, step82264⟩, step82265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17740 : Forces 13 101 8 [1,0,5,0,7,4,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39452
  decide +kernel

theorem step17741 : Forces 13 101 8 [1,0,5,0,0,4,7,3,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c624c4d120831a3082),(757,p 0xca64a5034910830e1882),(152,p 0x32992940d10840a1082),(454,p 0xa92948b10840a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17742 : Forces 13 101 8 [1,0,5,0,0,4,0,3,7,0,6,2] [] Required := by
  refine priced 10000 [(69,p 0x32629231482649cc4cd1883162882),(1042,p 0x32629231482649cc44d1883122082),(139,p 0x2239cc34910830e1882),(35,p 0x39ce2c910830e1882),(590,p 0xe738b10840e1882),(35,p 0x10840e1882)] ?_
  decide +kernel

theorem step82266 : Forces 13 101 10 [1,0,5,0,0,4,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82267 : Forces 13 101 10 [1,9,5,0,0,4,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step143079 : Forces 13 101 11 [1,0,5,9,0,4,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143080 : Forces 13 101 11 [1,10,5,9,0,4,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step143081 : Forces 13 101 11 [1,0,5,9,10,4,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step143082 : Forces 13 101 11 [1,0,5,9,0,4,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143083 : Forces 13 101 11 [1,0,5,9,0,4,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82268 : Forces 13 101 10 [1,0,5,9,0,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step143079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143080⟩, True.intro⟩, True.intro⟩, step143081⟩, True.intro⟩, step143082⟩, True.intro⟩, step143083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82269 : Forces 13 101 10 [1,0,5,0,9,4,0,3,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step82270 : Forces 13 101 10 [1,0,5,0,0,4,9,3,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82271 : Forces 13 101 10 [1,0,5,0,0,4,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39453 : Forces 13 101 9 [1,0,5,0,0,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step82266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82267⟩, True.intro⟩, step82268⟩, step82269⟩, True.intro⟩, step82270⟩, True.intro⟩, step82271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17743 : Forces 13 101 8 [1,0,5,0,0,4,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39453
  decide +kernel

theorem step8219 : Forces 13 101 7 [1,0,5,0,0,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17738⟩, True.intro⟩, step17739⟩, step17740⟩, True.intro⟩, step17741⟩, True.intro⟩, step17742⟩, step17743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3155 : Forces 13 101 6 [1,0,5,0,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8213⟩, True.intro⟩, step8214⟩, step8215⟩, True.intro⟩, step8216⟩, True.intro⟩, step8217⟩, step8218⟩, step8219⟩, True.intro⟩
  decide +kernel

end Pure13L101
