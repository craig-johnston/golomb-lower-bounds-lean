import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8097 : Forces 13 101 7 [1,0,4,0,5,0,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step38974 : Forces 13 101 9 [1,6,4,0,5,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step38975 : Forces 13 101 9 [1,6,4,8,5,0,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step38976 : Forces 13 101 9 [1,6,4,0,5,8,0,3,0,0,0,2] [] Required := by
  refine priced 10005 [(435,p 0x65964c4a0a92730939478c41862083102),(435,p 0x6595ca4a0990730839468c41852082902),(2173,p 0x195494a439ce)] ?_
  decide +kernel

theorem step38977 : Forces 13 101 9 [1,6,4,0,5,0,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step38978 : Forces 13 101 9 [1,6,4,0,5,0,0,3,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step81606 : Forces 13 101 10 [1,6,4,0,5,0,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81607 : Forces 13 101 10 [1,6,4,9,5,0,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step81608 : Forces 13 101 10 [1,6,4,0,5,9,0,3,0,8,0,2] [] Required := by
  refine priced 9999 [(83,p 0x3262d464c4a0a92730839468c41862083102),(750,p 0x3262d464c4a0a92730839468c41852082902),(167,p 0x3262d454a4a0990730839468a41852082902),(1333,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step81609 : Forces 13 101 10 [1,6,4,0,5,0,9,3,0,8,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e44831468a41852082902),(953,p 0x3262d454a4a04a4e44831458a41842082102),(476,p 0x62d625291a318a),(714,p 0x62d6)] ?_
  decide +kernel

theorem step81610 : Forces 13 101 10 [1,6,4,0,5,0,0,3,9,8,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b4154c831468c41852082902),(222,p 0x3262d4316918b4134c831468c41852082902),(126,p 0x3262d4316916b41344831468a41852082902),(159,p 0x19316a16b49344831458a41852082902),(601,p 0x3262d445118c5122106),(32,p 0xc98b51118c6122106),(31,p 0x316b22318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81611 : Forces 13 101 10 [1,6,4,0,5,0,0,3,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38979 : Forces 13 101 9 [1,6,4,0,5,0,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81607⟩, True.intro⟩, step81608⟩, step81609⟩, True.intro⟩, step81610⟩, True.intro⟩, step81611⟩, True.intro⟩
  decide +kernel

theorem step38980 : Forces 13 101 9 [1,6,4,0,5,0,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17474 : Forces 13 101 8 [1,6,4,0,5,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38975⟩, True.intro⟩, step38976⟩, step38977⟩, True.intro⟩, step38978⟩, step38979⟩, step38980⟩, True.intro⟩
  decide +kernel

theorem step8098 : Forces 13 101 7 [1,6,4,0,5,0,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17474
  decide +kernel

theorem step8099 : Forces 13 101 7 [1,0,4,6,5,0,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step17475 : Forces 13 101 8 [1,0,4,0,5,6,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step17476 : Forces 13 101 8 [1,7,4,0,5,6,0,3,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step17477 : Forces 13 101 8 [1,0,4,7,5,6,0,3,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step17478 : Forces 13 101 8 [1,0,4,0,5,6,7,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17479 : Forces 13 101 8 [1,0,4,0,5,6,0,3,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step38981 : Forces 13 101 9 [1,0,4,0,5,6,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step142424 : Forces 13 101 11 [1,8,4,0,5,6,0,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142425 : Forces 13 101 11 [1,8,4,10,5,6,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142426 : Forces 13 101 11 [1,8,4,0,5,6,10,3,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142427 : Forces 13 101 11 [1,8,4,0,5,6,0,3,10,7,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step142428 : Forces 13 101 11 [1,8,4,0,5,6,0,3,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81612 : Forces 13 101 10 [1,8,4,0,5,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142425⟩, True.intro⟩, True.intro⟩, step142426⟩, True.intro⟩, step142427⟩, True.intro⟩, step142428⟩, True.intro⟩
  decide +kernel

theorem step38982 : Forces 13 101 9 [1,8,4,0,5,6,0,3,0,7,0,2] [] Required := by
  refine advance 0 2 ?_ step81612
  decide +kernel

theorem step38983 : Forces 13 101 9 [1,0,4,8,5,6,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step38984 : Forces 13 101 9 [1,0,4,0,5,6,8,3,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step38985 : Forces 13 101 9 [1,0,4,0,5,6,0,3,8,7,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step81613 : Forces 13 101 10 [1,0,4,0,5,6,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step81614 : Forces 13 101 10 [1,9,4,0,5,6,0,3,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step81615 : Forces 13 101 10 [1,0,4,9,5,6,0,3,0,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step81616 : Forces 13 101 10 [1,0,4,0,5,6,9,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step81617 : Forces 13 101 10 [1,0,4,0,5,6,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step38986 : Forces 13 101 9 [1,0,4,0,5,6,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81614⟩, True.intro⟩, step81615⟩, True.intro⟩, True.intro⟩, step81616⟩, True.intro⟩, step81617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17480 : Forces 13 101 8 [1,0,4,0,5,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38982⟩, True.intro⟩, step38983⟩, True.intro⟩, True.intro⟩, step38984⟩, True.intro⟩, step38985⟩, True.intro⟩, step38986⟩, True.intro⟩
  decide +kernel

theorem step38987 : Forces 13 101 9 [1,0,4,0,5,6,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step38988 : Forces 13 101 9 [1,8,4,0,5,6,0,3,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38989 : Forces 13 101 9 [1,0,4,8,5,6,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step38990 : Forces 13 101 9 [1,0,4,0,5,6,8,3,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step38991 : Forces 13 101 9 [1,0,4,0,5,6,0,3,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step142429 : Forces 13 101 11 [1,0,4,0,5,6,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142430 : Forces 13 101 11 [1,10,4,0,5,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step142431 : Forces 13 101 11 [1,0,4,10,5,6,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step142432 : Forces 13 101 11 [1,0,4,0,5,6,10,3,0,8,7,2] [] Required := by
  refine priced 9996 [(145,p 0x64c4a0624e31261892932483224082),(72,p 0x64c4a0624e31261292932483224082),(145,p 0x64c4a0624e312612929320831a3082),(1377,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step142433 : Forces 13 101 11 [1,0,4,0,5,6,0,3,10,8,7,2] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step81618 : Forces 13 101 10 [1,0,4,0,5,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step142429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142430⟩, True.intro⟩, step142431⟩, True.intro⟩, True.intro⟩, step142432⟩, True.intro⟩, step142433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38992 : Forces 13 101 9 [1,0,4,0,5,6,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81618
  decide +kernel

theorem step17481 : Forces 13 101 8 [1,0,4,0,5,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step38987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38988⟩, True.intro⟩, step38989⟩, True.intro⟩, True.intro⟩, step38990⟩, True.intro⟩, step38991⟩, step38992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8100 : Forces 13 101 7 [1,0,4,0,5,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17476⟩, True.intro⟩, step17477⟩, True.intro⟩, True.intro⟩, step17478⟩, True.intro⟩, step17479⟩, step17480⟩, step17481⟩, True.intro⟩
  decide +kernel

theorem step17482 : Forces 13 101 8 [1,0,4,0,5,0,6,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step17483 : Forces 13 101 8 [1,7,4,0,5,0,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65964a4a0524e44831468a41852082902),(357,p 0x65954a4a04a4e44831458a41852082902),(179,p 0x19655252812939120c5162906),(1786,p 0x195494a4318c)] ?_
  decide +kernel

theorem step17484 : Forces 13 101 8 [1,0,4,7,5,0,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17485 : Forces 13 101 8 [1,0,4,0,5,7,6,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17486 : Forces 13 101 8 [1,0,4,0,5,0,6,3,7,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step38993 : Forces 13 101 9 [1,0,4,0,5,0,6,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38994 : Forces 13 101 9 [1,8,4,0,5,0,6,3,0,7,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38995 : Forces 13 101 9 [1,0,4,8,5,0,6,3,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38996 : Forces 13 101 9 [1,0,4,0,5,8,6,3,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38997 : Forces 13 101 9 [1,0,4,0,5,0,6,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step220608 : Forces 13 101 12 [1,0,4,0,5,0,6,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step220609 : Forces 13 101 12 [1,11,4,0,5,0,6,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step220610 : Forces 13 101 12 [1,0,4,11,5,0,6,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step220611 : Forces 13 101 12 [1,0,4,0,5,11,6,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220612 : Forces 13 101 12 [1,0,4,0,5,0,6,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142434 : Forces 13 101 11 [1,0,4,0,5,0,6,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220609⟩, True.intro⟩, step220610⟩, True.intro⟩, step220611⟩, True.intro⟩, True.intro⟩, step220612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81619 : Forces 13 101 10 [1,0,4,0,5,0,6,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142434
  decide +kernel

theorem step38998 : Forces 13 101 9 [1,0,4,0,5,0,6,3,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step81619
  decide +kernel

theorem step17487 : Forces 13 101 8 [1,0,4,0,5,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38994⟩, True.intro⟩, step38995⟩, True.intro⟩, step38996⟩, True.intro⟩, True.intro⟩, step38997⟩, True.intro⟩, step38998⟩, True.intro⟩
  decide +kernel

theorem step17488 : Forces 13 101 8 [1,0,4,0,5,0,6,3,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8101 : Forces 13 101 7 [1,0,4,0,5,0,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17483⟩, True.intro⟩, step17484⟩, True.intro⟩, step17485⟩, True.intro⟩, True.intro⟩, step17486⟩, step17487⟩, step17488⟩, True.intro⟩
  decide +kernel

theorem step8102 : Forces 13 101 7 [1,0,4,0,5,0,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step17489 : Forces 13 101 8 [1,0,4,0,5,0,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step81620 : Forces 13 101 10 [1,7,4,0,5,0,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81621 : Forces 13 101 10 [1,7,4,9,5,0,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step142435 : Forces 13 101 11 [1,7,4,0,5,9,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142436 : Forces 13 101 11 [1,7,4,10,5,9,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step142437 : Forces 13 101 11 [1,7,4,0,5,9,10,3,0,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142438 : Forces 13 101 11 [1,7,4,0,5,9,0,3,10,6,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step142439 : Forces 13 101 11 [1,7,4,0,5,9,0,3,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81622 : Forces 13 101 10 [1,7,4,0,5,9,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142436⟩, True.intro⟩, True.intro⟩, step142437⟩, True.intro⟩, step142438⟩, True.intro⟩, step142439⟩, True.intro⟩
  decide +kernel

theorem step81623 : Forces 13 101 10 [1,7,4,0,5,0,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81624 : Forces 13 101 10 [1,7,4,0,5,0,0,3,9,6,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81625 : Forces 13 101 10 [1,7,4,0,5,0,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38999 : Forces 13 101 9 [1,7,4,0,5,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81621⟩, True.intro⟩, step81622⟩, step81623⟩, True.intro⟩, step81624⟩, True.intro⟩, step81625⟩, True.intro⟩
  decide +kernel

theorem step17490 : Forces 13 101 8 [1,7,4,0,5,0,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step38999
  decide +kernel

theorem step17491 : Forces 13 101 8 [1,0,4,7,5,0,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step39000 : Forces 13 101 9 [1,0,4,0,5,7,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39001 : Forces 13 101 9 [1,8,4,0,5,7,0,3,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step39002 : Forces 13 101 9 [1,0,4,8,5,7,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step39003 : Forces 13 101 9 [1,0,4,0,5,7,8,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39004 : Forces 13 101 9 [1,0,4,0,5,7,0,3,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step81626 : Forces 13 101 10 [1,0,4,0,5,7,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step81627 : Forces 13 101 10 [1,9,4,0,5,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step81628 : Forces 13 101 10 [1,0,4,9,5,7,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step81629 : Forces 13 101 10 [1,0,4,0,5,7,9,3,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step81630 : Forces 13 101 10 [1,0,4,0,5,7,0,3,9,6,8,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step39005 : Forces 13 101 9 [1,0,4,0,5,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step81626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81627⟩, True.intro⟩, step81628⟩, True.intro⟩, True.intro⟩, step81629⟩, True.intro⟩, step81630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17492 : Forces 13 101 8 [1,0,4,0,5,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step39000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39001⟩, True.intro⟩, step39002⟩, True.intro⟩, True.intro⟩, step39003⟩, True.intro⟩, step39004⟩, True.intro⟩, step39005⟩, True.intro⟩
  decide +kernel

theorem step39006 : Forces 13 101 9 [1,0,4,0,5,0,7,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39007 : Forces 13 101 9 [1,8,4,0,5,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(600,p 0x3262d464c4a0524e44831468a41852082902),(733,p 0x3262d454a4a04a4e44831458a41842082102),(67,p 0xc98b515292812939120c5162106),(1000,p 0xc5ac318c)] ?_
  decide +kernel

theorem step39008 : Forces 13 101 9 [1,0,4,8,5,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39009 : Forces 13 101 9 [1,0,4,0,5,8,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39010 : Forces 13 101 9 [1,0,4,0,5,0,7,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39011 : Forces 13 101 9 [1,0,4,0,5,0,7,3,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17493 : Forces 13 101 8 [1,0,4,0,5,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step39006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39007⟩, True.intro⟩, step39008⟩, True.intro⟩, step39009⟩, True.intro⟩, True.intro⟩, step39010⟩, True.intro⟩, step39011⟩, True.intro⟩
  decide +kernel

theorem step17494 : Forces 13 101 8 [1,0,4,0,5,0,0,3,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step39012 : Forces 13 101 9 [1,0,4,0,5,0,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39013 : Forces 13 101 9 [1,8,4,0,5,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39014 : Forces 13 101 9 [1,0,4,8,5,0,0,3,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step39015 : Forces 13 101 9 [1,0,4,0,5,8,0,3,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step142440 : Forces 13 101 11 [1,0,4,0,5,0,8,3,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142441 : Forces 13 101 11 [1,10,4,0,5,0,8,3,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step142442 : Forces 13 101 11 [1,0,4,10,5,0,8,3,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step142443 : Forces 13 101 11 [1,0,4,0,5,10,8,3,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step142444 : Forces 13 101 11 [1,0,4,0,5,0,8,3,10,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81631 : Forces 13 101 10 [1,0,4,0,5,0,8,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step142440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142441⟩, True.intro⟩, step142442⟩, True.intro⟩, step142443⟩, True.intro⟩, True.intro⟩, step142444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39016 : Forces 13 101 9 [1,0,4,0,5,0,8,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step81631
  decide +kernel

theorem step39017 : Forces 13 101 9 [1,0,4,0,5,0,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step17495 : Forces 13 101 8 [1,0,4,0,5,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step39012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39013⟩, True.intro⟩, step39014⟩, True.intro⟩, step39015⟩, step39016⟩, True.intro⟩, step39017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8103 : Forces 13 101 7 [1,0,4,0,5,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17490⟩, True.intro⟩, step17491⟩, True.intro⟩, step17492⟩, step17493⟩, True.intro⟩, step17494⟩, True.intro⟩, step17495⟩, True.intro⟩
  decide +kernel

theorem step17496 : Forces 13 101 8 [1,0,4,0,5,0,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step17497 : Forces 13 101 8 [1,7,4,0,5,0,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17498 : Forces 13 101 8 [1,0,4,7,5,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c9894194c9314418818c3162882),(113,p 0x32c989419448314418818c3162882),(674,p 0x32c989413448314418818c3162882),(112,p 0x1964c4a09a2418a18c4162882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step81632 : Forces 13 101 10 [1,0,4,0,5,7,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step220613 : Forces 13 101 12 [1,9,4,0,5,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step220614 : Forces 13 101 12 [1,9,4,11,5,7,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step220615 : Forces 13 101 12 [1,9,4,0,5,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220616 : Forces 13 101 12 [1,9,4,0,5,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step440242 : Forces 13 101 16 [1,9,4,0,5,7,0,3,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440243 : Forces 13 101 16 [1,9,4,15,5,7,0,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step447671 : Forces 13 101 17 [1,9,4,0,5,7,15,3,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447672 : Forces 13 101 17 [1,9,4,16,5,7,15,3,0,11,6,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step447673 : Forces 13 101 17 [1,9,4,0,5,7,15,3,16,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440244 : Forces 13 101 16 [1,9,4,0,5,7,15,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step447671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447674 : Forces 13 101 17 [1,9,4,0,5,7,0,3,15,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447675 : Forces 13 101 17 [1,9,4,16,5,7,0,3,15,11,6,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step447676 : Forces 13 101 17 [1,9,4,0,5,7,16,3,15,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step440245 : Forces 13 101 16 [1,9,4,0,5,7,0,3,15,11,6,2] [] Required := by
  refine splitGap ?_ step447674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447675⟩, True.intro⟩, True.intro⟩, step447676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422311 : Forces 13 101 15 [1,9,4,0,5,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step440242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440243⟩, True.intro⟩, True.intro⟩, step440244⟩, True.intro⟩, step440245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384514 : Forces 13 101 14 [1,9,4,0,5,7,0,3,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step422311
  decide +kernel

theorem step313921 : Forces 13 101 13 [1,9,4,0,5,7,0,3,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step384514
  decide +kernel

theorem step220617 : Forces 13 101 12 [1,9,4,0,5,7,0,3,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step313921
  decide +kernel

theorem step142445 : Forces 13 101 11 [1,9,4,0,5,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220614⟩, True.intro⟩, True.intro⟩, step220615⟩, True.intro⟩, step220616⟩, step220617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81633 : Forces 13 101 10 [1,9,4,0,5,7,0,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step142445
  decide +kernel

theorem step81634 : Forces 13 101 10 [1,0,4,9,5,7,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step81635 : Forces 13 101 10 [1,0,4,0,5,7,9,3,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step81636 : Forces 13 101 10 [1,0,4,0,5,7,0,3,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step142446 : Forces 13 101 11 [1,0,4,0,5,7,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142447 : Forces 13 101 11 [1,10,4,0,5,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step142448 : Forces 13 101 11 [1,0,4,10,5,7,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step142449 : Forces 13 101 11 [1,0,4,0,5,7,10,3,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step142450 : Forces 13 101 11 [1,0,4,0,5,7,0,3,10,9,6,2] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step81637 : Forces 13 101 10 [1,0,4,0,5,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step142446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142447⟩, True.intro⟩, step142448⟩, True.intro⟩, True.intro⟩, step142449⟩, True.intro⟩, step142450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39018 : Forces 13 101 9 [1,0,4,0,5,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step81632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81633⟩, True.intro⟩, step81634⟩, True.intro⟩, True.intro⟩, step81635⟩, True.intro⟩, step81636⟩, step81637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17499 : Forces 13 101 8 [1,0,4,0,5,7,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39018
  decide +kernel

theorem step81638 : Forces 13 101 10 [1,0,4,0,5,0,7,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step81639 : Forces 13 101 10 [1,9,4,0,5,0,7,3,0,0,6,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step81640 : Forces 13 101 10 [1,0,4,9,5,0,7,3,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb25250252722418a1cc4162882),(208,p 0x1925290e1882),(417,p 0xa1082)] ?_
  decide +kernel

theorem step81641 : Forces 13 101 10 [1,0,4,0,5,9,7,3,0,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261492932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step81642 : Forces 13 101 10 [1,0,4,0,5,0,7,3,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c99262911483162882),(417,p 0x398c10840a1082),(417,p 0x10840a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step220618 : Forces 13 101 12 [1,0,4,0,5,0,7,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step220619 : Forces 13 101 12 [1,11,4,0,5,0,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step220620 : Forces 13 101 12 [1,0,4,11,5,0,7,3,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step220621 : Forces 13 101 12 [1,0,4,0,5,11,7,3,0,9,6,2] [] Required := by
  refine priced 10004 [(395,p 0x64c4a0624e31261492912083162882),(526,p 0x992940b14830e1882),(658,p 0x264a5014840e1882),(526,p 0x4a5214840e1882)] ?_
  decide +kernel

theorem step220622 : Forces 13 101 12 [1,0,4,0,5,0,7,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142451 : Forces 13 101 11 [1,0,4,0,5,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220619⟩, True.intro⟩, step220620⟩, True.intro⟩, step220621⟩, True.intro⟩, True.intro⟩, step220622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81643 : Forces 13 101 10 [1,0,4,0,5,0,7,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step142451
  decide +kernel

theorem step39019 : Forces 13 101 9 [1,0,4,0,5,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step81638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81639⟩, True.intro⟩, step81640⟩, True.intro⟩, step81641⟩, True.intro⟩, True.intro⟩, step81642⟩, step81643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17500 : Forces 13 101 8 [1,0,4,0,5,0,7,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39019
  decide +kernel

theorem step17501 : Forces 13 101 8 [1,0,4,0,5,0,0,3,7,0,6,2] [] Required := by
  refine priced 10001 [(231,p 0x326292314832a92628d1883162882),(23,p 0x32629231482a992628d1883162882),(716,p 0x326292314826992628d1883162882),(23,p 0x32629231482678c628b1483162882),(116,p 0xa52841ce10840e1882),(796,p 0xa1082)] ?_
  decide +kernel

theorem step81644 : Forces 13 101 10 [1,0,4,0,5,0,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step81645 : Forces 13 101 10 [1,9,4,0,5,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step81646 : Forces 13 101 10 [1,0,4,9,5,0,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step142452 : Forces 13 101 11 [1,0,4,0,5,9,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142453 : Forces 13 101 11 [1,10,4,0,5,9,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step142454 : Forces 13 101 11 [1,0,4,10,5,9,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step142455 : Forces 13 101 11 [1,0,4,0,5,9,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142456 : Forces 13 101 11 [1,0,4,0,5,9,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81647 : Forces 13 101 10 [1,0,4,0,5,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142453⟩, True.intro⟩, step142454⟩, True.intro⟩, True.intro⟩, step142455⟩, True.intro⟩, step142456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142457 : Forces 13 101 11 [1,0,4,0,5,0,9,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142458 : Forces 13 101 11 [1,10,4,0,5,0,9,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step142459 : Forces 13 101 11 [1,0,4,10,5,0,9,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step142460 : Forces 13 101 11 [1,0,4,0,5,10,9,3,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step142461 : Forces 13 101 11 [1,0,4,0,5,0,9,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81648 : Forces 13 101 10 [1,0,4,0,5,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142458⟩, True.intro⟩, step142459⟩, True.intro⟩, step142460⟩, True.intro⟩, True.intro⟩, step142461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81649 : Forces 13 101 10 [1,0,4,0,5,0,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39020 : Forces 13 101 9 [1,0,4,0,5,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step81644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81645⟩, True.intro⟩, step81646⟩, True.intro⟩, step81647⟩, step81648⟩, True.intro⟩, step81649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17502 : Forces 13 101 8 [1,0,4,0,5,0,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39020
  decide +kernel

theorem step8104 : Forces 13 101 7 [1,0,4,0,5,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17497⟩, True.intro⟩, step17498⟩, True.intro⟩, step17499⟩, step17500⟩, True.intro⟩, step17501⟩, step17502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3129 : Forces 13 101 6 [1,0,4,0,5,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8098⟩, True.intro⟩, step8099⟩, True.intro⟩, step8100⟩, step8101⟩, True.intro⟩, step8102⟩, step8103⟩, step8104⟩, True.intro⟩
  decide +kernel

end Pure13L101
