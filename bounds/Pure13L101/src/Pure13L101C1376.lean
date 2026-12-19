import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8171 : Forces 13 101 7 [1,0,5,0,4,0,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39246 : Forces 13 101 9 [1,6,5,0,4,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step39247 : Forces 13 101 9 [1,6,5,8,4,0,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step39248 : Forces 13 101 9 [1,6,5,0,4,8,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step39249 : Forces 13 101 9 [1,6,5,0,4,0,8,3,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step39250 : Forces 13 101 9 [1,6,5,0,4,0,0,3,8,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step81993 : Forces 13 101 10 [1,6,5,0,4,0,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81994 : Forces 13 101 10 [1,6,5,9,4,0,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step142790 : Forces 13 101 11 [1,6,5,0,4,9,0,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142791 : Forces 13 101 11 [1,6,5,10,4,9,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142792 : Forces 13 101 11 [1,6,5,0,4,9,10,3,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step142793 : Forces 13 101 11 [1,6,5,0,4,9,0,3,10,8,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step142794 : Forces 13 101 11 [1,6,5,0,4,9,0,3,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81995 : Forces 13 101 10 [1,6,5,0,4,9,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142791⟩, True.intro⟩, True.intro⟩, step142792⟩, True.intro⟩, step142793⟩, True.intro⟩, step142794⟩, True.intro⟩
  decide +kernel

theorem step81996 : Forces 13 101 10 [1,6,5,0,4,0,9,3,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81997 : Forces 13 101 10 [1,6,5,0,4,0,0,3,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81998 : Forces 13 101 10 [1,6,5,0,4,0,0,3,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39251 : Forces 13 101 9 [1,6,5,0,4,0,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81994⟩, True.intro⟩, step81995⟩, step81996⟩, True.intro⟩, step81997⟩, True.intro⟩, step81998⟩, True.intro⟩
  decide +kernel

theorem step81999 : Forces 13 101 10 [1,6,5,0,4,0,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step82000 : Forces 13 101 10 [1,6,5,9,4,0,0,3,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step82001 : Forces 13 101 10 [1,6,5,0,4,9,0,3,0,0,8,2] [] Required := by
  refine priced 10002 [(455,p 0x1964c4a0992730839468c41862083102),(454,p 0x1954a4a0990730839468c41852082902),(3182,p 0x5494a439ce),(454,p 0x5294)] ?_
  decide +kernel

theorem step82002 : Forces 13 101 10 [1,6,5,0,4,0,9,3,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step82003 : Forces 13 101 10 [1,6,5,0,4,0,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step82004 : Forces 13 101 10 [1,6,5,0,4,0,0,3,0,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step39252 : Forces 13 101 9 [1,6,5,0,4,0,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82000⟩, True.intro⟩, step82001⟩, step82002⟩, True.intro⟩, step82003⟩, step82004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17629 : Forces 13 101 8 [1,6,5,0,4,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39247⟩, True.intro⟩, step39248⟩, step39249⟩, True.intro⟩, step39250⟩, step39251⟩, step39252⟩, True.intro⟩
  decide +kernel

theorem step8172 : Forces 13 101 7 [1,6,5,0,4,0,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17629
  decide +kernel

theorem step8173 : Forces 13 101 7 [1,0,5,6,4,0,0,3,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2c9894154c8314318818c3162882),(222,p 0xcb2c9894134c8314318818c3162882),(126,p 0x65964b4a09a2418a18c4162882),(159,p 0x32cae52504d120c5162882),(601,p 0x32ca64a5045118c50e1882),(32,p 0xcb2992941118c60e1882),(31,p 0x32a92949118c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17630 : Forces 13 101 8 [1,0,5,0,4,6,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step17631 : Forces 13 101 8 [1,7,5,0,4,6,0,3,0,0,0,2] [] Required := by
  refine priced 40 [(2,p 0x65964c4a0a92730939488e41862083102),(1,p 0x65964c4a0a92730939468c41852082902),(2,p 0x6554c94a041ce),(6,p 0x325294)] ?_
  decide +kernel

theorem step17632 : Forces 13 101 8 [1,0,5,7,4,6,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step17633 : Forces 13 101 8 [1,0,5,0,4,6,7,3,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step17634 : Forces 13 101 8 [1,0,5,0,4,6,0,3,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 10 ?_
  decide +kernel

theorem step39253 : Forces 13 101 9 [1,0,5,0,4,6,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39254 : Forces 13 101 9 [1,8,5,0,4,6,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(577,p 0x3262d464c4a0a92730939468c41862083102),(385,p 0xc98b51529282241cc20e51a2906),(384,p 0xc98b51529282241cc1ce5162106),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step39255 : Forces 13 101 9 [1,0,5,8,4,6,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39256 : Forces 13 101 9 [1,0,5,0,4,6,8,3,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39257 : Forces 13 101 9 [1,0,5,0,4,6,0,3,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step39258 : Forces 13 101 9 [1,0,5,0,4,6,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step17635 : Forces 13 101 8 [1,0,5,0,4,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39254⟩, True.intro⟩, step39255⟩, True.intro⟩, True.intro⟩, step39256⟩, True.intro⟩, step39257⟩, True.intro⟩, step39258⟩, True.intro⟩
  decide +kernel

theorem step39259 : Forces 13 101 9 [1,0,5,0,4,6,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step39260 : Forces 13 101 9 [1,8,5,0,4,6,0,3,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39261 : Forces 13 101 9 [1,0,5,8,4,6,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step39262 : Forces 13 101 9 [1,0,5,0,4,6,8,3,0,0,7,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(833,p 0x32992940910830e1882),(625,p 0x2e992940910830e1882)] ?_
  decide +kernel

theorem step39263 : Forces 13 101 9 [1,0,5,0,4,6,0,3,8,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a41324e610728d1883162882),(833,p 0x19314918a41324e610728d1883122082),(556,p 0x41ce10840e1882)] ?_
  decide +kernel

theorem step220858 : Forces 13 101 12 [1,0,5,0,4,6,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step220859 : Forces 13 101 12 [1,11,5,0,4,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220860 : Forces 13 101 12 [1,0,5,11,4,6,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220861 : Forces 13 101 12 [1,0,5,0,4,6,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220862 : Forces 13 101 12 [1,0,5,0,4,6,0,3,11,8,7,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step142795 : Forces 13 101 11 [1,0,5,0,4,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220859⟩, True.intro⟩, step220860⟩, True.intro⟩, True.intro⟩, step220861⟩, True.intro⟩, step220862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82005 : Forces 13 101 10 [1,0,5,0,4,6,0,3,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step142795
  decide +kernel

theorem step39264 : Forces 13 101 9 [1,0,5,0,4,6,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step82005
  decide +kernel

theorem step17636 : Forces 13 101 8 [1,0,5,0,4,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step39259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39260⟩, True.intro⟩, step39261⟩, True.intro⟩, True.intro⟩, step39262⟩, True.intro⟩, step39263⟩, step39264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8174 : Forces 13 101 7 [1,0,5,0,4,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17631⟩, True.intro⟩, step17632⟩, True.intro⟩, True.intro⟩, step17633⟩, True.intro⟩, step17634⟩, step17635⟩, step17636⟩, True.intro⟩
  decide +kernel

theorem step17637 : Forces 13 101 8 [1,0,5,0,4,0,6,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step17638 : Forces 13 101 8 [1,7,5,0,4,0,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65964a4a0524e44831468a41852082902),(357,p 0x65954a4a04a4e44831458a41852082902),(179,p 0x19655252812939120c5162906),(1786,p 0x195494a4318c)] ?_
  decide +kernel

theorem step17639 : Forces 13 101 8 [1,0,5,7,4,0,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17640 : Forces 13 101 8 [1,0,5,0,4,7,6,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17641 : Forces 13 101 8 [1,0,5,0,4,0,6,3,7,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step39265 : Forces 13 101 9 [1,0,5,0,4,0,6,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39266 : Forces 13 101 9 [1,8,5,0,4,0,6,3,0,7,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39267 : Forces 13 101 9 [1,0,5,8,4,0,6,3,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39268 : Forces 13 101 9 [1,0,5,0,4,8,6,3,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39269 : Forces 13 101 9 [1,0,5,0,4,0,6,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39270 : Forces 13 101 9 [1,0,5,0,4,0,6,3,0,7,8,2] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062911c83162882),(166,p 0xa94940949c890628b14830e1882),(167,p 0x5494a0890628b14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step17642 : Forces 13 101 8 [1,0,5,0,4,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39266⟩, True.intro⟩, step39267⟩, True.intro⟩, step39268⟩, True.intro⟩, True.intro⟩, step39269⟩, True.intro⟩, step39270⟩, True.intro⟩
  decide +kernel

theorem step17643 : Forces 13 101 8 [1,0,5,0,4,0,6,3,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8175 : Forces 13 101 7 [1,0,5,0,4,0,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17638⟩, True.intro⟩, step17639⟩, True.intro⟩, step17640⟩, True.intro⟩, True.intro⟩, step17641⟩, step17642⟩, step17643⟩, True.intro⟩
  decide +kernel

theorem step8176 : Forces 13 101 7 [1,0,5,0,4,0,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step17644 : Forces 13 101 8 [1,0,5,0,4,0,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82006 : Forces 13 101 10 [1,7,5,0,4,0,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82007 : Forces 13 101 10 [1,7,5,9,4,0,0,3,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step82008 : Forces 13 101 10 [1,7,5,0,4,9,0,3,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step82009 : Forces 13 101 10 [1,7,5,0,4,0,9,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82010 : Forces 13 101 10 [1,7,5,0,4,0,0,3,9,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step82011 : Forces 13 101 10 [1,7,5,0,4,0,0,3,0,6,9,2] [] Required := by
  refine priced 10005 [(938,p 0xc98941544831468c41852082902),(625,p 0x1294913463142108),(625,p 0x89a318a)] ?_
  decide +kernel

theorem step39271 : Forces 13 101 9 [1,7,5,0,4,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step82006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82007⟩, True.intro⟩, step82008⟩, step82009⟩, True.intro⟩, step82010⟩, True.intro⟩, step82011⟩, True.intro⟩
  decide +kernel

theorem step17645 : Forces 13 101 8 [1,7,5,0,4,0,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step39271
  decide +kernel

theorem step17646 : Forces 13 101 8 [1,0,5,7,4,0,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step39272 : Forces 13 101 9 [1,0,5,0,4,7,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step142796 : Forces 13 101 11 [1,8,5,0,4,7,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142797 : Forces 13 101 11 [1,8,5,10,4,7,0,3,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step142798 : Forces 13 101 11 [1,8,5,0,4,7,10,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142799 : Forces 13 101 11 [1,8,5,0,4,7,0,3,10,6,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step440313 : Forces 13 101 16 [1,8,5,0,4,7,0,3,0,6,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440314 : Forces 13 101 16 [1,8,5,15,4,7,0,3,0,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440315 : Forces 13 101 16 [1,8,5,0,4,7,15,3,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step440316 : Forces 13 101 16 [1,8,5,0,4,7,0,3,15,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step422392 : Forces 13 101 15 [1,8,5,0,4,7,0,3,0,6,10,2] [] Required := by
  refine splitGap ?_ step440313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440314⟩, True.intro⟩, True.intro⟩, step440315⟩, True.intro⟩, step440316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384670 : Forces 13 101 14 [1,8,5,0,4,7,0,3,0,6,10,2] [] Required := by
  refine advance 0 3 ?_ step422392
  decide +kernel

theorem step314152 : Forces 13 101 13 [1,8,5,0,4,7,0,3,0,6,10,2] [] Required := by
  refine advance 1 3 ?_ step384670
  decide +kernel

theorem step220863 : Forces 13 101 12 [1,8,5,0,4,7,0,3,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step314152
  decide +kernel

theorem step142800 : Forces 13 101 11 [1,8,5,0,4,7,0,3,0,6,10,2] [] Required := by
  refine advance 4 6 ?_ step220863
  decide +kernel

theorem step82012 : Forces 13 101 10 [1,8,5,0,4,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142797⟩, True.intro⟩, True.intro⟩, step142798⟩, True.intro⟩, step142799⟩, True.intro⟩, step142800⟩, True.intro⟩
  decide +kernel

theorem step39273 : Forces 13 101 9 [1,8,5,0,4,7,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step82012
  decide +kernel

theorem step39274 : Forces 13 101 9 [1,0,5,8,4,7,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39275 : Forces 13 101 9 [1,0,5,0,4,7,8,3,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39276 : Forces 13 101 9 [1,0,5,0,4,7,0,3,8,6,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82013 : Forces 13 101 10 [1,0,5,0,4,7,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82014 : Forces 13 101 10 [1,9,5,0,4,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82015 : Forces 13 101 10 [1,0,5,9,4,7,0,3,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step82016 : Forces 13 101 10 [1,0,5,0,4,7,9,3,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step82017 : Forces 13 101 10 [1,0,5,0,4,7,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step39277 : Forces 13 101 9 [1,0,5,0,4,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step82013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82014⟩, True.intro⟩, step82015⟩, True.intro⟩, True.intro⟩, step82016⟩, True.intro⟩, step82017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17647 : Forces 13 101 8 [1,0,5,0,4,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step39272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39273⟩, True.intro⟩, step39274⟩, True.intro⟩, True.intro⟩, step39275⟩, True.intro⟩, step39276⟩, True.intro⟩, step39277⟩, True.intro⟩
  decide +kernel

theorem step39278 : Forces 13 101 9 [1,0,5,0,4,0,7,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39279 : Forces 13 101 9 [1,8,5,0,4,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(600,p 0x3262d464c4a0524e44831468a41852082902),(733,p 0x3262d454a4a04a4e44831458a41842082102),(67,p 0xc98b515292812939120c5162106),(1000,p 0xc5ac318c)] ?_
  decide +kernel

theorem step39280 : Forces 13 101 9 [1,0,5,8,4,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39281 : Forces 13 101 9 [1,0,5,0,4,8,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39282 : Forces 13 101 9 [1,0,5,0,4,0,7,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39283 : Forces 13 101 9 [1,0,5,0,4,0,7,3,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17648 : Forces 13 101 8 [1,0,5,0,4,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step39278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39279⟩, True.intro⟩, step39280⟩, True.intro⟩, step39281⟩, True.intro⟩, True.intro⟩, step39282⟩, True.intro⟩, step39283⟩, True.intro⟩
  decide +kernel

theorem step17649 : Forces 13 101 8 [1,0,5,0,4,0,0,3,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step39284 : Forces 13 101 9 [1,0,5,0,4,0,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39285 : Forces 13 101 9 [1,8,5,0,4,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39286 : Forces 13 101 9 [1,0,5,8,4,0,0,3,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step142801 : Forces 13 101 11 [1,0,5,0,4,8,0,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142802 : Forces 13 101 11 [1,10,5,0,4,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step142803 : Forces 13 101 11 [1,0,5,10,4,8,0,3,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step142804 : Forces 13 101 11 [1,0,5,0,4,8,10,3,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142805 : Forces 13 101 11 [1,0,5,0,4,8,0,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82018 : Forces 13 101 10 [1,0,5,0,4,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142802⟩, True.intro⟩, step142803⟩, True.intro⟩, True.intro⟩, step142804⟩, True.intro⟩, step142805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39287 : Forces 13 101 9 [1,0,5,0,4,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step82018
  decide +kernel

theorem step142806 : Forces 13 101 11 [1,0,5,0,4,0,8,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142807 : Forces 13 101 11 [1,10,5,0,4,0,8,3,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step142808 : Forces 13 101 11 [1,0,5,10,4,0,8,3,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step142809 : Forces 13 101 11 [1,0,5,0,4,10,8,3,0,6,7,2] [] Required := by
  refine priced 10000 [(294,p 0x64c4a0624e2d2612929120831a3082),(1765,p 0x13252812938b10830e1882)] ?_
  decide +kernel

theorem step142810 : Forces 13 101 11 [1,0,5,0,4,0,8,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82019 : Forces 13 101 10 [1,0,5,0,4,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142807⟩, True.intro⟩, step142808⟩, True.intro⟩, step142809⟩, True.intro⟩, True.intro⟩, step142810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39288 : Forces 13 101 9 [1,0,5,0,4,0,8,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step82019
  decide +kernel

theorem step39289 : Forces 13 101 9 [1,0,5,0,4,0,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step17650 : Forces 13 101 8 [1,0,5,0,4,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step39284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39285⟩, True.intro⟩, step39286⟩, True.intro⟩, step39287⟩, step39288⟩, True.intro⟩, step39289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8177 : Forces 13 101 7 [1,0,5,0,4,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17645⟩, True.intro⟩, step17646⟩, True.intro⟩, step17647⟩, step17648⟩, True.intro⟩, step17649⟩, True.intro⟩, step17650⟩, True.intro⟩
  decide +kernel

theorem step17651 : Forces 13 101 8 [1,0,5,0,4,0,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step17652 : Forces 13 101 8 [1,7,5,0,4,0,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17653 : Forces 13 101 8 [1,0,5,7,4,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c9894194c9314418818c3162882),(113,p 0x32c989419448314418818c3162882),(674,p 0x32c989413448314418818c3162882),(112,p 0x1964c4a09a2418a18c4162882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step82020 : Forces 13 101 10 [1,0,5,0,4,7,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step314153 : Forces 13 101 13 [1,9,5,0,4,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314154 : Forces 13 101 13 [1,9,5,12,4,7,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314155 : Forces 13 101 13 [1,9,5,0,4,7,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step314156 : Forces 13 101 13 [1,9,5,0,4,7,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step384671 : Forces 13 101 14 [1,9,5,0,4,7,0,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384672 : Forces 13 101 14 [1,9,5,13,4,7,0,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step384673 : Forces 13 101 14 [1,9,5,0,4,7,13,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step384674 : Forces 13 101 14 [1,9,5,0,4,7,0,3,13,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x992730839468c41852082902),(2,p 0x39ce)] ?_
  decide +kernel

theorem step314157 : Forces 13 101 13 [1,9,5,0,4,7,0,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384672⟩, True.intro⟩, True.intro⟩, step384673⟩, True.intro⟩, step384674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220864 : Forces 13 101 12 [1,9,5,0,4,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step314153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314154⟩, True.intro⟩, True.intro⟩, step314155⟩, True.intro⟩, step314156⟩, step314157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142811 : Forces 13 101 11 [1,9,5,0,4,7,0,3,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step220864
  decide +kernel

theorem step82021 : Forces 13 101 10 [1,9,5,0,4,7,0,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step142811
  decide +kernel

theorem step82022 : Forces 13 101 10 [1,0,5,9,4,7,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82023 : Forces 13 101 10 [1,0,5,0,4,7,9,3,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step82024 : Forces 13 101 10 [1,0,5,0,4,7,0,3,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step142812 : Forces 13 101 11 [1,0,5,0,4,7,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142813 : Forces 13 101 11 [1,10,5,0,4,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step142814 : Forces 13 101 11 [1,0,5,10,4,7,0,3,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step142815 : Forces 13 101 11 [1,0,5,0,4,7,10,3,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step142816 : Forces 13 101 11 [1,0,5,0,4,7,0,3,10,9,6,2] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step82025 : Forces 13 101 10 [1,0,5,0,4,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step142812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142813⟩, True.intro⟩, step142814⟩, True.intro⟩, True.intro⟩, step142815⟩, True.intro⟩, step142816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39290 : Forces 13 101 9 [1,0,5,0,4,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step82020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82021⟩, True.intro⟩, step82022⟩, True.intro⟩, True.intro⟩, step82023⟩, True.intro⟩, step82024⟩, step82025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17654 : Forces 13 101 8 [1,0,5,0,4,7,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39290
  decide +kernel

theorem step82026 : Forces 13 101 10 [1,0,5,0,4,0,7,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step82027 : Forces 13 101 10 [1,9,5,0,4,0,7,3,0,0,6,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step82028 : Forces 13 101 10 [1,0,5,9,4,0,7,3,0,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0624e4c831441881cc3162882),(179,p 0xcaa4a50252722418a1cc4122082),(714,p 0x294a0a1082)] ?_
  decide +kernel

theorem step82029 : Forces 13 101 10 [1,0,5,0,4,9,7,3,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(185,p 0x1964c4a0524e252612928f1883162882),(1667,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step82030 : Forces 13 101 10 [1,0,5,0,4,0,7,3,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c99262911483162882),(417,p 0x398c10840a1082),(417,p 0x10840a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step220865 : Forces 13 101 12 [1,0,5,0,4,0,7,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step220866 : Forces 13 101 12 [1,11,5,0,4,0,7,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220867 : Forces 13 101 12 [1,0,5,11,4,0,7,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220868 : Forces 13 101 12 [1,0,5,0,4,11,7,3,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step220869 : Forces 13 101 12 [1,0,5,0,4,0,7,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142817 : Forces 13 101 11 [1,0,5,0,4,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220866⟩, True.intro⟩, step220867⟩, True.intro⟩, step220868⟩, True.intro⟩, True.intro⟩, step220869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82031 : Forces 13 101 10 [1,0,5,0,4,0,7,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step142817
  decide +kernel

theorem step39291 : Forces 13 101 9 [1,0,5,0,4,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step82026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82027⟩, True.intro⟩, step82028⟩, True.intro⟩, step82029⟩, True.intro⟩, True.intro⟩, step82030⟩, step82031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17655 : Forces 13 101 8 [1,0,5,0,4,0,7,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39291
  decide +kernel

theorem step17656 : Forces 13 101 8 [1,0,5,0,4,0,0,3,7,0,6,2] [] Required := by
  refine priced 10001 [(231,p 0x326292314832a92628d1883162882),(23,p 0x32629231482a992628d1883162882),(716,p 0x326292314826992628d1883162882),(23,p 0x32629231482678c628b1483162882),(116,p 0xa52841ce10840e1882),(796,p 0xa1082)] ?_
  decide +kernel

theorem step82032 : Forces 13 101 10 [1,0,5,0,4,0,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82033 : Forces 13 101 10 [1,9,5,0,4,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step82034 : Forces 13 101 10 [1,0,5,9,4,0,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step82035 : Forces 13 101 10 [1,0,5,0,4,9,0,3,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step142818 : Forces 13 101 11 [1,0,5,0,4,0,9,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142819 : Forces 13 101 11 [1,10,5,0,4,0,9,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step142820 : Forces 13 101 11 [1,0,5,10,4,0,9,3,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step142821 : Forces 13 101 11 [1,0,5,0,4,10,9,3,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b14830e1882)] ?_
  decide +kernel

theorem step142822 : Forces 13 101 11 [1,0,5,0,4,0,9,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82036 : Forces 13 101 10 [1,0,5,0,4,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142819⟩, True.intro⟩, step142820⟩, True.intro⟩, step142821⟩, True.intro⟩, True.intro⟩, step142822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82037 : Forces 13 101 10 [1,0,5,0,4,0,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39292 : Forces 13 101 9 [1,0,5,0,4,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step82032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82033⟩, True.intro⟩, step82034⟩, True.intro⟩, step82035⟩, step82036⟩, True.intro⟩, step82037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17657 : Forces 13 101 8 [1,0,5,0,4,0,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39292
  decide +kernel

theorem step8178 : Forces 13 101 7 [1,0,5,0,4,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17652⟩, True.intro⟩, step17653⟩, True.intro⟩, step17654⟩, step17655⟩, True.intro⟩, step17656⟩, step17657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3146 : Forces 13 101 6 [1,0,5,0,4,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8172⟩, True.intro⟩, step8173⟩, True.intro⟩, step8174⟩, step8175⟩, True.intro⟩, step8176⟩, step8177⟩, step8178⟩, True.intro⟩
  decide +kernel

theorem step3147 : Forces 13 101 6 [1,0,0,5,4,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1965931282a99062883106962882),(527,p 0x196592d282689062873105962882),(526,p 0x19294a0a1082)] ?_
  decide +kernel

end Pure13L101
