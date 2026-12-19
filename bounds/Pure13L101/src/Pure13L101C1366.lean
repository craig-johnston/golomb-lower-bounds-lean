import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8105 : Forces 13 101 7 [1,0,4,0,0,5,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39021 : Forces 13 101 9 [1,6,4,0,0,5,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step39022 : Forces 13 101 9 [1,6,4,8,0,5,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39023 : Forces 13 101 9 [1,6,4,0,8,5,0,3,0,0,0,2] [] Required := by
  refine priced 9999 [(385,p 0x65964c4a0a94730939478c41862083102),(384,p 0x65964c4a0a92730839478c41862083102),(769,p 0x195494a439ce),(770,p 0x64a52839ce),(384,p 0x325294)] ?_
  decide +kernel

theorem step39024 : Forces 13 101 9 [1,6,4,0,0,5,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step39025 : Forces 13 101 9 [1,6,4,0,0,5,0,3,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step81650 : Forces 13 101 10 [1,6,4,0,0,5,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81651 : Forces 13 101 10 [1,6,4,9,0,5,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step313922 : Forces 13 101 13 [1,6,4,0,9,5,0,3,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step313923 : Forces 13 101 13 [1,6,4,12,9,5,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step313924 : Forces 13 101 13 [1,6,4,0,9,5,12,3,0,8,0,2] [] Required := by
  refine priced 20 [(2,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928122106),(1,p 0xc98b5132528122106)] ?_
  decide +kernel

theorem step313925 : Forces 13 101 13 [1,6,4,0,9,5,0,3,12,8,0,2] [] Required := by
  refine priced 20 [(2,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xc5ac41ce)] ?_
  decide +kernel

theorem step313926 : Forces 13 101 13 [1,6,4,0,9,5,0,3,0,8,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step220623 : Forces 13 101 12 [1,6,4,0,9,5,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step313922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313923⟩, True.intro⟩, True.intro⟩, step313924⟩, True.intro⟩, step313925⟩, True.intro⟩, step313926⟩, True.intro⟩
  decide +kernel

theorem step142462 : Forces 13 101 11 [1,6,4,0,9,5,0,3,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step220623
  decide +kernel

theorem step81652 : Forces 13 101 10 [1,6,4,0,9,5,0,3,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step142462
  decide +kernel

theorem step81653 : Forces 13 101 10 [1,6,4,0,0,5,9,3,0,8,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step81654 : Forces 13 101 10 [1,6,4,0,0,5,0,3,9,8,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b41524e62268c41852082902),(222,p 0x3262d4316918b41324e62268c41852082902),(126,p 0x3262d4316916b41320e62268a41852082902),(159,p 0x19316a16b49320e62258a41852082902),(601,p 0x3262d44483986922106),(32,p 0xc98b50839c5922106),(31,p 0x18b58839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81655 : Forces 13 101 10 [1,6,4,0,0,5,0,3,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39026 : Forces 13 101 9 [1,6,4,0,0,5,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81651⟩, step81652⟩, True.intro⟩, step81653⟩, True.intro⟩, step81654⟩, True.intro⟩, step81655⟩, True.intro⟩
  decide +kernel

theorem step39027 : Forces 13 101 9 [1,6,4,0,0,5,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17503 : Forces 13 101 8 [1,6,4,0,0,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39022⟩, step39023⟩, True.intro⟩, step39024⟩, True.intro⟩, step39025⟩, step39026⟩, step39027⟩, True.intro⟩
  decide +kernel

theorem step8106 : Forces 13 101 7 [1,6,4,0,0,5,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17503
  decide +kernel

theorem step8107 : Forces 13 101 7 [1,0,4,6,0,5,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step17504 : Forces 13 101 8 [1,0,4,0,6,5,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step17505 : Forces 13 101 8 [1,7,4,0,6,5,0,3,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step17506 : Forces 13 101 8 [1,0,4,7,6,5,0,3,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step17507 : Forces 13 101 8 [1,0,4,0,6,5,7,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17508 : Forces 13 101 8 [1,0,4,0,6,5,0,3,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step39028 : Forces 13 101 9 [1,0,4,0,6,5,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step142463 : Forces 13 101 11 [1,8,4,0,6,5,0,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142464 : Forces 13 101 11 [1,8,4,10,6,5,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142465 : Forces 13 101 11 [1,8,4,0,6,5,10,3,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142466 : Forces 13 101 11 [1,8,4,0,6,5,0,3,10,7,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step142467 : Forces 13 101 11 [1,8,4,0,6,5,0,3,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81656 : Forces 13 101 10 [1,8,4,0,6,5,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142464⟩, True.intro⟩, True.intro⟩, step142465⟩, True.intro⟩, step142466⟩, True.intro⟩, step142467⟩, True.intro⟩
  decide +kernel

theorem step39029 : Forces 13 101 9 [1,8,4,0,6,5,0,3,0,7,0,2] [] Required := by
  refine advance 0 2 ?_ step81656
  decide +kernel

theorem step39030 : Forces 13 101 9 [1,0,4,8,6,5,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39031 : Forces 13 101 9 [1,0,4,0,6,5,8,3,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39032 : Forces 13 101 9 [1,0,4,0,6,5,0,3,8,7,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step81657 : Forces 13 101 10 [1,0,4,0,6,5,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step81658 : Forces 13 101 10 [1,9,4,0,6,5,0,3,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step81659 : Forces 13 101 10 [1,0,4,9,6,5,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step81660 : Forces 13 101 10 [1,0,4,0,6,5,9,3,0,7,8,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step81661 : Forces 13 101 10 [1,0,4,0,6,5,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step39033 : Forces 13 101 9 [1,0,4,0,6,5,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81658⟩, True.intro⟩, step81659⟩, True.intro⟩, True.intro⟩, step81660⟩, True.intro⟩, step81661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17509 : Forces 13 101 8 [1,0,4,0,6,5,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39029⟩, True.intro⟩, step39030⟩, True.intro⟩, True.intro⟩, step39031⟩, True.intro⟩, step39032⟩, True.intro⟩, step39033⟩, True.intro⟩
  decide +kernel

theorem step39034 : Forces 13 101 9 [1,0,4,0,6,5,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step39035 : Forces 13 101 9 [1,8,4,0,6,5,0,3,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39036 : Forces 13 101 9 [1,0,4,8,6,5,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step39037 : Forces 13 101 9 [1,0,4,0,6,5,8,3,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39038 : Forces 13 101 9 [1,0,4,0,6,5,0,3,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step142468 : Forces 13 101 11 [1,0,4,0,6,5,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142469 : Forces 13 101 11 [1,10,4,0,6,5,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step142470 : Forces 13 101 11 [1,0,4,10,6,5,0,3,0,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step142471 : Forces 13 101 11 [1,0,4,0,6,5,10,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step142472 : Forces 13 101 11 [1,0,4,0,6,5,0,3,10,8,7,2] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step81662 : Forces 13 101 10 [1,0,4,0,6,5,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step142468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142469⟩, True.intro⟩, step142470⟩, True.intro⟩, True.intro⟩, step142471⟩, True.intro⟩, step142472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39039 : Forces 13 101 9 [1,0,4,0,6,5,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81662
  decide +kernel

theorem step17510 : Forces 13 101 8 [1,0,4,0,6,5,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step39034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39035⟩, True.intro⟩, step39036⟩, True.intro⟩, True.intro⟩, step39037⟩, True.intro⟩, step39038⟩, step39039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8108 : Forces 13 101 7 [1,0,4,0,6,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17505⟩, True.intro⟩, step17506⟩, True.intro⟩, True.intro⟩, step17507⟩, True.intro⟩, step17508⟩, step17509⟩, step17510⟩, True.intro⟩
  decide +kernel

theorem step8109 : Forces 13 101 7 [1,0,4,0,0,5,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step8110 : Forces 13 101 7 [1,0,4,0,0,5,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step17511 : Forces 13 101 8 [1,0,4,0,0,5,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step81663 : Forces 13 101 10 [1,7,4,0,0,5,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81664 : Forces 13 101 10 [1,7,4,9,0,5,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142473 : Forces 13 101 11 [1,7,4,0,9,5,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142474 : Forces 13 101 11 [1,7,4,10,9,5,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step142475 : Forces 13 101 11 [1,7,4,0,9,5,10,3,0,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142476 : Forces 13 101 11 [1,7,4,0,9,5,0,3,10,6,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step142477 : Forces 13 101 11 [1,7,4,0,9,5,0,3,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81665 : Forces 13 101 10 [1,7,4,0,9,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142474⟩, True.intro⟩, True.intro⟩, step142475⟩, True.intro⟩, step142476⟩, True.intro⟩, step142477⟩, True.intro⟩
  decide +kernel

theorem step81666 : Forces 13 101 10 [1,7,4,0,0,5,9,3,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81667 : Forces 13 101 10 [1,7,4,0,0,5,0,3,9,6,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81668 : Forces 13 101 10 [1,7,4,0,0,5,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39040 : Forces 13 101 9 [1,7,4,0,0,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81664⟩, step81665⟩, True.intro⟩, step81666⟩, True.intro⟩, step81667⟩, True.intro⟩, step81668⟩, True.intro⟩
  decide +kernel

theorem step17512 : Forces 13 101 8 [1,7,4,0,0,5,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step39040
  decide +kernel

theorem step17513 : Forces 13 101 8 [1,0,4,7,0,5,0,3,0,6,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step39041 : Forces 13 101 9 [1,0,4,0,7,5,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39042 : Forces 13 101 9 [1,8,4,0,7,5,0,3,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step39043 : Forces 13 101 9 [1,0,4,8,7,5,0,3,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step39044 : Forces 13 101 9 [1,0,4,0,7,5,8,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39045 : Forces 13 101 9 [1,0,4,0,7,5,0,3,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step81669 : Forces 13 101 10 [1,0,4,0,7,5,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step81670 : Forces 13 101 10 [1,9,4,0,7,5,0,3,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step81671 : Forces 13 101 10 [1,0,4,9,7,5,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step81672 : Forces 13 101 10 [1,0,4,0,7,5,9,3,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step81673 : Forces 13 101 10 [1,0,4,0,7,5,0,3,9,6,8,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step39046 : Forces 13 101 9 [1,0,4,0,7,5,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step81669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81670⟩, True.intro⟩, step81671⟩, True.intro⟩, True.intro⟩, step81672⟩, True.intro⟩, step81673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17514 : Forces 13 101 8 [1,0,4,0,7,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step39041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39042⟩, True.intro⟩, step39043⟩, True.intro⟩, True.intro⟩, step39044⟩, True.intro⟩, step39045⟩, True.intro⟩, step39046⟩, True.intro⟩
  decide +kernel

theorem step17515 : Forces 13 101 8 [1,0,4,0,0,5,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17516 : Forces 13 101 8 [1,0,4,0,0,5,0,3,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step39047 : Forces 13 101 9 [1,0,4,0,0,5,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step39048 : Forces 13 101 9 [1,8,4,0,0,5,0,3,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39049 : Forces 13 101 9 [1,0,4,8,0,5,0,3,0,6,7,2] [] Required := by
  refine priced 40 [(2,p 0xc98941524e622394818a3122082),(4,p 0xa94941120e61a314814a3122082),(1,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step39050 : Forces 13 101 9 [1,0,4,0,8,5,0,3,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step39051 : Forces 13 101 9 [1,0,4,0,0,5,8,3,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step39052 : Forces 13 101 9 [1,0,4,0,0,5,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step17517 : Forces 13 101 8 [1,0,4,0,0,5,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step39047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39048⟩, True.intro⟩, step39049⟩, step39050⟩, True.intro⟩, step39051⟩, True.intro⟩, step39052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8111 : Forces 13 101 7 [1,0,4,0,0,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17512⟩, True.intro⟩, step17513⟩, step17514⟩, True.intro⟩, step17515⟩, True.intro⟩, step17516⟩, True.intro⟩, step17517⟩, True.intro⟩
  decide +kernel

theorem step17518 : Forces 13 101 8 [1,0,4,0,0,5,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step17519 : Forces 13 101 8 [1,7,4,0,0,5,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17520 : Forces 13 101 8 [1,0,4,7,0,5,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(85,p 0x32c98941728e622414820a31a3082),(593,p 0x32c98941324e622314818a3122082),(254,p 0x32a94941320e61a314814a3122082),(43,p 0x32a94941120e61a314814a3122082),(254,p 0x32a92941120e61a314814a3122082),(381,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step81674 : Forces 13 101 10 [1,0,4,0,7,5,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step220624 : Forces 13 101 12 [1,9,4,0,7,5,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step220625 : Forces 13 101 12 [1,9,4,11,7,5,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step220626 : Forces 13 101 12 [1,9,4,0,7,5,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220627 : Forces 13 101 12 [1,9,4,0,7,5,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step440246 : Forces 13 101 16 [1,9,4,0,7,5,0,3,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440247 : Forces 13 101 16 [1,9,4,15,7,5,0,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step440248 : Forces 13 101 16 [1,9,4,0,7,5,15,3,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step447677 : Forces 13 101 17 [1,9,4,0,7,5,0,3,15,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447678 : Forces 13 101 17 [1,9,4,16,7,5,0,3,15,11,6,2] [] Required := by
  refine collision 2 6 8 11 32 ?_
  decide +kernel

theorem step447679 : Forces 13 101 17 [1,9,4,0,7,5,16,3,15,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step440249 : Forces 13 101 16 [1,9,4,0,7,5,0,3,15,11,6,2] [] Required := by
  refine splitGap ?_ step447677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447678⟩, True.intro⟩, True.intro⟩, step447679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422312 : Forces 13 101 15 [1,9,4,0,7,5,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step440246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440247⟩, True.intro⟩, True.intro⟩, step440248⟩, True.intro⟩, step440249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384515 : Forces 13 101 14 [1,9,4,0,7,5,0,3,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step422312
  decide +kernel

theorem step313927 : Forces 13 101 13 [1,9,4,0,7,5,0,3,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step384515
  decide +kernel

theorem step220628 : Forces 13 101 12 [1,9,4,0,7,5,0,3,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step313927
  decide +kernel

theorem step142478 : Forces 13 101 11 [1,9,4,0,7,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220625⟩, True.intro⟩, True.intro⟩, step220626⟩, True.intro⟩, step220627⟩, step220628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81675 : Forces 13 101 10 [1,9,4,0,7,5,0,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step142478
  decide +kernel

theorem step81676 : Forces 13 101 10 [1,0,4,9,7,5,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step81677 : Forces 13 101 10 [1,0,4,0,7,5,9,3,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step81678 : Forces 13 101 10 [1,0,4,0,7,5,0,3,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step142479 : Forces 13 101 11 [1,0,4,0,7,5,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142480 : Forces 13 101 11 [1,10,4,0,7,5,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step142481 : Forces 13 101 11 [1,0,4,10,7,5,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step142482 : Forces 13 101 11 [1,0,4,0,7,5,10,3,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step142483 : Forces 13 101 11 [1,0,4,0,7,5,0,3,10,9,6,2] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step81679 : Forces 13 101 10 [1,0,4,0,7,5,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step142479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142480⟩, True.intro⟩, step142481⟩, True.intro⟩, True.intro⟩, step142482⟩, True.intro⟩, step142483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39053 : Forces 13 101 9 [1,0,4,0,7,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step81674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81675⟩, True.intro⟩, step81676⟩, True.intro⟩, True.intro⟩, step81677⟩, True.intro⟩, step81678⟩, step81679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17521 : Forces 13 101 8 [1,0,4,0,7,5,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39053
  decide +kernel

theorem step17522 : Forces 13 101 8 [1,0,4,0,0,5,7,3,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c624c4d120831a3082),(757,p 0xca64a5034910830e1882),(152,p 0x32992940d10840a1082),(454,p 0xa92948b10840a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17523 : Forces 13 101 8 [1,0,4,0,0,5,0,3,7,0,6,2] [] Required := by
  refine priced 10000 [(69,p 0x32629231482649cc4cd1883162882),(1042,p 0x32629231482649cc44d1883122082),(139,p 0x2239cc34910830e1882),(35,p 0x39ce2c910830e1882),(590,p 0xe738b10840e1882),(35,p 0x10840e1882)] ?_
  decide +kernel

theorem step81680 : Forces 13 101 10 [1,0,4,0,0,5,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step81681 : Forces 13 101 10 [1,9,4,0,0,5,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step81682 : Forces 13 101 10 [1,0,4,9,0,5,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step142484 : Forces 13 101 11 [1,0,4,0,9,5,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142485 : Forces 13 101 11 [1,10,4,0,9,5,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step142486 : Forces 13 101 11 [1,0,4,10,9,5,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step142487 : Forces 13 101 11 [1,0,4,0,9,5,10,3,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step142488 : Forces 13 101 11 [1,0,4,0,9,5,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81683 : Forces 13 101 10 [1,0,4,0,9,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142485⟩, True.intro⟩, step142486⟩, True.intro⟩, True.intro⟩, step142487⟩, True.intro⟩, step142488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81684 : Forces 13 101 10 [1,0,4,0,0,5,9,3,0,7,6,2] [] Required := by
  refine priced 10005 [(385,p 0xc98940c49c624c4d120831a3082),(384,p 0x2a4a5034b10830e1882),(769,p 0x2a4a5034910830e1882),(385,p 0x34910830e1882)] ?_
  decide +kernel

theorem step81685 : Forces 13 101 10 [1,0,4,0,0,5,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39054 : Forces 13 101 9 [1,0,4,0,0,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step81680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81681⟩, True.intro⟩, step81682⟩, step81683⟩, True.intro⟩, step81684⟩, True.intro⟩, step81685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17524 : Forces 13 101 8 [1,0,4,0,0,5,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39054
  decide +kernel

theorem step8112 : Forces 13 101 7 [1,0,4,0,0,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17519⟩, True.intro⟩, step17520⟩, step17521⟩, True.intro⟩, step17522⟩, True.intro⟩, step17523⟩, step17524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3130 : Forces 13 101 6 [1,0,4,0,0,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8106⟩, True.intro⟩, step8107⟩, step8108⟩, True.intro⟩, step8109⟩, True.intro⟩, step8110⟩, step8111⟩, step8112⟩, True.intro⟩
  decide +kernel

theorem step8113 : Forces 13 101 7 [1,0,4,0,0,0,5,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939344f1483162882),(1,p 0x1965925281293913cd1083122082),(1,p 0x32ca64a503cd14840e1882)] ?_
  decide +kernel

theorem step8114 : Forces 13 101 7 [1,6,4,0,0,0,5,3,0,0,0,2] [] Required := by
  refine priced 10002 [(213,p 0xcb2c94940a49c9a258a41842082102),(319,p 0xcb2a94940a49c8a258a41842082102),(213,p 0xcb2a94940a49c89e58a41842082102),(851,p 0xcb2a92940949c89e58a41842082102),(106,p 0x196494a489648841842082102),(958,p 0x65525291a294a),(425,p 0x195494a4294a)] ?_
  decide +kernel

theorem step8115 : Forces 13 101 7 [1,0,4,6,0,0,5,3,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step17525 : Forces 13 101 8 [1,0,4,0,6,0,5,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step17526 : Forces 13 101 8 [1,7,4,0,6,0,5,3,0,0,0,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step17527 : Forces 13 101 8 [1,0,4,7,6,0,5,3,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17528 : Forces 13 101 8 [1,0,4,0,6,7,5,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17529 : Forces 13 101 8 [1,0,4,0,6,0,5,3,7,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17530 : Forces 13 101 8 [1,0,4,0,6,0,5,3,0,7,0,2] [] Required := by
  refine priced 9998 [(446,p 0x64c5a8c98940c49c99062911c83162882),(119,p 0x64c5a8c96940a49c890628b1483122082),(506,p 0x64c5a8a94940949c890628b1483122082),(149,p 0x64c5a8a92940949c890628b10830e1882),(1042,p 0x316b0a1082)] ?_
  decide +kernel

theorem step142489 : Forces 13 101 11 [1,0,4,0,6,0,5,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step313928 : Forces 13 101 13 [1,10,4,0,6,0,5,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step313929 : Forces 13 101 13 [1,10,4,12,6,0,5,3,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x32c98940c49c99062883103986),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step313930 : Forces 13 101 13 [1,10,4,0,6,12,5,3,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x6532528162106),(1,p 0x5d32528122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step313931 : Forces 13 101 13 [1,10,4,0,6,0,5,3,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step384516 : Forces 13 101 14 [1,10,4,0,6,0,5,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384517 : Forces 13 101 14 [1,10,4,13,6,0,5,3,0,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step384518 : Forces 13 101 14 [1,10,4,0,6,13,5,3,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step384519 : Forces 13 101 14 [1,10,4,0,6,0,5,3,13,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step313932 : Forces 13 101 13 [1,10,4,0,6,0,5,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step384516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384517⟩, True.intro⟩, step384518⟩, True.intro⟩, True.intro⟩, step384519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220629 : Forces 13 101 12 [1,10,4,0,6,0,5,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313929⟩, True.intro⟩, step313930⟩, True.intro⟩, True.intro⟩, step313931⟩, step313932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142490 : Forces 13 101 11 [1,10,4,0,6,0,5,3,0,0,7,2] [] Required := by
  refine advance 0 2 ?_ step220629
  decide +kernel

theorem step142491 : Forces 13 101 11 [1,0,4,10,6,0,5,3,0,0,7,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step142492 : Forces 13 101 11 [1,0,4,0,6,10,5,3,0,0,7,2] [] Required := by
  refine priced 9996 [(145,p 0x1964c4a0624e31261892932483224082),(72,p 0x1964c4a0624e31261292932483224082),(145,p 0x1964c4a0624e312612929320831a3082),(1377,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step142493 : Forces 13 101 11 [1,0,4,0,6,0,5,3,10,0,7,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51ca9262912083162882),(1,p 0x19314918a40c51c890628b1483162882)] ?_
  decide +kernel

theorem step220630 : Forces 13 101 12 [1,0,4,0,6,0,5,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step384520 : Forces 13 101 14 [1,11,4,0,6,0,5,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384521 : Forces 13 101 14 [1,11,4,13,6,0,5,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step384522 : Forces 13 101 14 [1,11,4,0,6,13,5,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step384523 : Forces 13 101 14 [1,11,4,0,6,0,5,3,13,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step313933 : Forces 13 101 13 [1,11,4,0,6,0,5,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step384520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384521⟩, True.intro⟩, step384522⟩, True.intro⟩, True.intro⟩, step384523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220631 : Forces 13 101 12 [1,11,4,0,6,0,5,3,0,10,7,2] [] Required := by
  refine advance 0 2 ?_ step313933
  decide +kernel

theorem step220632 : Forces 13 101 12 [1,0,4,11,6,0,5,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step220633 : Forces 13 101 12 [1,0,4,0,6,11,5,3,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step220634 : Forces 13 101 12 [1,0,4,0,6,0,5,3,11,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step142494 : Forces 13 101 11 [1,0,4,0,6,0,5,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step220630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220631⟩, True.intro⟩, step220632⟩, True.intro⟩, step220633⟩, True.intro⟩, True.intro⟩, step220634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81686 : Forces 13 101 10 [1,0,4,0,6,0,5,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142490⟩, True.intro⟩, step142491⟩, True.intro⟩, step142492⟩, True.intro⟩, True.intro⟩, step142493⟩, step142494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39055 : Forces 13 101 9 [1,0,4,0,6,0,5,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81686
  decide +kernel

theorem step17531 : Forces 13 101 8 [1,0,4,0,6,0,5,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step39055
  decide +kernel

theorem step8116 : Forces 13 101 7 [1,0,4,0,6,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17526⟩, True.intro⟩, step17527⟩, True.intro⟩, step17528⟩, True.intro⟩, True.intro⟩, step17529⟩, step17530⟩, step17531⟩, True.intro⟩
  decide +kernel

theorem step8117 : Forces 13 101 7 [1,0,4,0,0,6,5,3,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step8118 : Forces 13 101 7 [1,0,4,0,0,0,5,3,6,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step17532 : Forces 13 101 8 [1,0,4,0,0,0,5,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step17533 : Forces 13 101 8 [1,7,4,0,0,0,5,3,0,6,0,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step17534 : Forces 13 101 8 [1,0,4,7,0,0,5,3,0,6,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c98940c49c8a241481ca3162882),(715,p 0x64c5a8992941114a5122082)] ?_
  decide +kernel

theorem step17535 : Forces 13 101 8 [1,0,4,0,7,0,5,3,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a8b94940a49c890628b1483122082),(834,p 0x64c5a8a94940949c890628b1483122082),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step17536 : Forces 13 101 8 [1,0,4,0,0,7,5,3,0,6,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17537 : Forces 13 101 8 [1,0,4,0,0,0,5,3,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step17538 : Forces 13 101 8 [1,0,4,0,0,0,5,3,0,6,7,2] [] Required := by
  refine priced 10000 [(652,p 0x19312818939344f1883162882),(761,p 0x992941134b10830e1882),(54,p 0xd2cb10830e1882),(381,p 0x34b10840e1882),(54,p 0x294a)] ?_
  decide +kernel

theorem step8119 : Forces 13 101 7 [1,0,4,0,0,0,5,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17533⟩, True.intro⟩, step17534⟩, step17535⟩, step17536⟩, True.intro⟩, True.intro⟩, step17537⟩, True.intro⟩, step17538⟩, True.intro⟩
  decide +kernel

theorem step8120 : Forces 13 101 7 [1,0,4,0,0,0,5,3,0,0,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3131 : Forces 13 101 6 [1,0,4,0,0,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8114⟩, True.intro⟩, step8115⟩, step8116⟩, step8117⟩, True.intro⟩, True.intro⟩, step8118⟩, step8119⟩, step8120⟩, True.intro⟩
  decide +kernel

theorem step3132 : Forces 13 101 6 [1,0,4,0,0,0,0,3,5,0,0,2] [] Required := by
  refine priced 10004 [(902,p 0x1964c524629055344d1883162882),(82,p 0x1964c52462904d344b1483122082),(82,p 0xcae52924d134910830e1882),(164,p 0x62d644f2c910830e1882),(163,p 0x62d63cd14a50e1882),(164,p 0x18b58f18c60e1882)] ?_
  decide +kernel

end Pure13L101
