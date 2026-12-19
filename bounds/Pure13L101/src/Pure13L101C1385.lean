import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8228 : Forces 13 101 7 [1,0,0,0,5,4,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc20e51e5962882),(1,p 0x1965925282641cc1ce51a4922082),(1,p 0xcb299294111ce61638e1882)] ?_
  decide +kernel

theorem step39469 : Forces 13 101 9 [1,6,0,0,5,4,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step39470 : Forces 13 101 9 [1,6,8,0,5,4,0,3,0,0,0,2] [] Required := by
  refine priced 9998 [(694,p 0x65964c4a0a92730939488c41862083102),(278,p 0x65954a4a089073073942108),(278,p 0x6554c94a039ce),(1389,p 0x325294)] ?_
  decide +kernel

theorem step39471 : Forces 13 101 9 [1,6,0,8,5,4,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39472 : Forces 13 101 9 [1,6,0,0,5,4,8,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step39473 : Forces 13 101 9 [1,6,0,0,5,4,0,3,8,0,0,2] [] Required := by
  refine priced 10000 [(111,p 0x659314918a41524e612729134618830c2),(111,p 0x659314918a41524e612728d34618830c2),(667,p 0x659314918a41524e612728d2c518828c2),(111,p 0x659314918a41324e610728d2c518828c2),(111,p 0xc94a5091c318818c2)] ?_
  decide +kernel

theorem step39474 : Forces 13 101 9 [1,6,0,0,5,4,0,3,0,8,0,2] [] Required := by
  refine priced 9998 [(476,p 0x64c5a8c98941728e614729134618830c2),(238,p 0x64c5a8c98941524e612729134618830c2),(1429,p 0xc5ac18c6),(952,p 0x5ad6)] ?_
  decide +kernel

theorem step221081 : Forces 13 101 12 [1,6,0,0,5,4,0,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314354 : Forces 13 101 13 [1,6,11,0,5,4,0,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314355 : Forces 13 101 13 [1,6,11,12,5,4,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step314356 : Forces 13 101 13 [1,6,11,0,5,4,12,3,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908)] ?_
  decide +kernel

theorem step314357 : Forces 13 101 13 [1,6,11,0,5,4,0,3,12,0,8,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c520a94730939488c41862083102),(86,p 0x64a52489073083942908)] ?_
  decide +kernel

theorem step384815 : Forces 13 101 14 [1,6,11,0,5,4,0,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384816 : Forces 13 101 14 [1,6,11,13,5,4,0,3,0,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step384817 : Forces 13 101 14 [1,6,11,0,5,4,13,3,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step422462 : Forces 13 101 15 [1,6,11,0,5,4,0,3,13,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422463 : Forces 13 101 15 [1,6,11,14,5,4,0,3,13,12,8,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step422464 : Forces 13 101 15 [1,6,11,0,5,4,14,3,13,12,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step384818 : Forces 13 101 14 [1,6,11,0,5,4,0,3,13,12,8,2] [] Required := by
  refine splitGap ?_ step422462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422463⟩, True.intro⟩, True.intro⟩, step422464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314358 : Forces 13 101 13 [1,6,11,0,5,4,0,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step384815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384816⟩, True.intro⟩, True.intro⟩, step384817⟩, True.intro⟩, step384818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221082 : Forces 13 101 12 [1,6,11,0,5,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314355⟩, True.intro⟩, True.intro⟩, step314356⟩, True.intro⟩, step314357⟩, step314358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221083 : Forces 13 101 12 [1,6,0,11,5,4,0,3,0,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c834618830c2),(454,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step221084 : Forces 13 101 12 [1,6,0,0,5,4,11,3,0,0,8,2] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0624e31261892933c618830c2),(1191,p 0x653252812938d24318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step221085 : Forces 13 101 12 [1,6,0,0,5,4,0,3,11,0,8,2] [] Required := by
  refine priced 9998 [(143,p 0x19314918a41930e614729134618830c2),(571,p 0x19314918a41528e612729134618830c2),(1429,p 0xa52818c6)] ?_
  decide +kernel

theorem step314359 : Forces 13 101 13 [1,6,0,0,5,4,0,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314360 : Forces 13 101 13 [1,6,12,0,5,4,0,3,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step314361 : Forces 13 101 13 [1,6,0,12,5,4,0,3,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step314362 : Forces 13 101 13 [1,6,0,0,5,4,12,3,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step314363 : Forces 13 101 13 [1,6,0,0,5,4,0,3,12,11,8,2] [] Required := by
  refine priced 14 [(1,p 0x1728e612729134618830c2)] ?_
  decide +kernel

theorem step221086 : Forces 13 101 12 [1,6,0,0,5,4,0,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step314359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314360⟩, step314361⟩, True.intro⟩, True.intro⟩, step314362⟩, True.intro⟩, step314363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143103 : Forces 13 101 11 [1,6,0,0,5,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step221081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221082⟩, step221083⟩, True.intro⟩, True.intro⟩, step221084⟩, True.intro⟩, step221085⟩, step221086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82296 : Forces 13 101 10 [1,6,0,0,5,4,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143103
  decide +kernel

theorem step39475 : Forces 13 101 9 [1,6,0,0,5,4,0,3,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step82296
  decide +kernel

theorem step17759 : Forces 13 101 8 [1,6,0,0,5,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39470⟩, step39471⟩, True.intro⟩, True.intro⟩, step39472⟩, True.intro⟩, step39473⟩, step39474⟩, step39475⟩, True.intro⟩
  decide +kernel

theorem step8229 : Forces 13 101 7 [1,6,0,0,5,4,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17759
  decide +kernel

theorem step17760 : Forces 13 101 8 [1,0,6,0,5,4,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step17761 : Forces 13 101 8 [1,7,6,0,5,4,0,3,0,0,0,2] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a94730939488e41862083102),(666,p 0x6554c94a039ce),(1334,p 0x325294),(666,p 0x2e5294)] ?_
  decide +kernel

theorem step17762 : Forces 13 101 8 [1,0,6,7,5,4,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step17763 : Forces 13 101 8 [1,0,6,0,5,4,7,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17764 : Forces 13 101 8 [1,0,6,0,5,4,0,3,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step17765 : Forces 13 101 8 [1,0,6,0,5,4,0,3,0,7,0,2] [] Required := by
  refine priced 10004 [(366,p 0x64c5a8c98941528e612729118831a3082),(366,p 0x64c5a8c98941320e610728d1883122082),(244,p 0x64c5a8a94941120e610728d14830e1882),(244,p 0x64c5a8a94941120e60e728b10830e1882),(1097,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17766 : Forces 13 101 8 [1,0,6,0,5,4,0,3,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8230 : Forces 13 101 7 [1,0,6,0,5,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17761⟩, True.intro⟩, step17762⟩, True.intro⟩, True.intro⟩, step17763⟩, True.intro⟩, step17764⟩, step17765⟩, step17766⟩, True.intro⟩
  decide +kernel

theorem step8231 : Forces 13 101 7 [1,0,0,6,5,4,0,3,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step8232 : Forces 13 101 7 [1,0,0,0,5,4,6,3,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 9 ?_
  decide +kernel

theorem step8233 : Forces 13 101 7 [1,0,0,0,5,4,0,3,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 9 ?_
  decide +kernel

theorem step17767 : Forces 13 101 8 [1,0,0,0,5,4,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step17768 : Forces 13 101 8 [1,7,0,0,5,4,0,3,0,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x64c5a8c98941728e614729134618830c2),(357,p 0x64c5a8c98941528e612729134618830c2),(1429,p 0xc5ac18c6),(1071,p 0x5ad6)] ?_
  decide +kernel

theorem step17769 : Forces 13 101 8 [1,0,7,0,5,4,0,3,0,6,0,2] [] Required := by
  refine priced 10004 [(366,p 0x64c5a8c98941528e612729118831a3082),(366,p 0x64c5a8c98941320e610728d1883122082),(244,p 0x64c5a8a94941120e610728d14830e1882),(244,p 0x64c5a8a94941120e60e728b10830e1882),(1097,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17770 : Forces 13 101 8 [1,0,0,7,5,4,0,3,0,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17771 : Forces 13 101 8 [1,0,0,0,5,4,7,3,0,6,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8c98940b49c5a4c25252279a3082),(128,p 0x3262d464c4a05a4e2d262269a3082),(45,p 0x3262d464c4a0524e29261e69a3082),(21,p 0xc98b51931281e6922082),(157,p 0xc98b51931281a4922082),(160,p 0xc98b51929281a4922082),(602,p 0xc98b51729281a4922082),(21,p 0xc98b51729281a48e1882),(157,p 0xc98b51729281a38e1882),(20,p 0xc98b51725281a38e1882),(140,p 0x3262d42d291a38e1882),(206,p 0x3262d425291238e1882)] ?_
  decide +kernel

theorem step17772 : Forces 13 101 8 [1,0,0,0,5,4,0,3,7,6,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step17773 : Forces 13 101 8 [1,0,0,0,5,4,0,3,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8234 : Forces 13 101 7 [1,0,0,0,5,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17768⟩, step17769⟩, step17770⟩, True.intro⟩, True.intro⟩, step17771⟩, True.intro⟩, step17772⟩, True.intro⟩, step17773⟩, True.intro⟩
  decide +kernel

theorem step17774 : Forces 13 101 8 [1,0,0,0,5,4,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step17775 : Forces 13 101 8 [1,7,0,0,5,4,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step143104 : Forces 13 101 11 [1,0,7,0,5,4,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step314364 : Forces 13 101 13 [1,10,7,0,5,4,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314365 : Forces 13 101 13 [1,10,7,12,5,4,0,3,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step314366 : Forces 13 101 13 [1,10,7,0,5,4,12,3,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908)] ?_
  decide +kernel

theorem step314367 : Forces 13 101 13 [1,10,7,0,5,4,0,3,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939468c41852082902),(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xc98a48c520992730939468c41842082102)] ?_
  decide +kernel

theorem step314368 : Forces 13 101 13 [1,10,7,0,5,4,0,3,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step221087 : Forces 13 101 12 [1,10,7,0,5,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step314364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314365⟩, True.intro⟩, True.intro⟩, step314366⟩, True.intro⟩, step314367⟩, step314368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143105 : Forces 13 101 11 [1,10,7,0,5,4,0,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step221087
  decide +kernel

theorem step143106 : Forces 13 101 11 [1,0,7,10,5,4,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step143107 : Forces 13 101 11 [1,0,7,0,5,4,10,3,0,0,6,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step143108 : Forces 13 101 11 [1,0,7,0,5,4,0,3,10,0,6,2] [] Required := by
  refine priced 10003 [(46,p 0x19314918a41930e618729320831a3082),(91,p 0x19314918a41524e612729320831a3082),(46,p 0x19314918a41524e612729120831a3082),(867,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step221088 : Forces 13 101 12 [1,0,7,0,5,4,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step221089 : Forces 13 101 12 [1,11,7,0,5,4,0,3,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221090 : Forces 13 101 12 [1,0,7,11,5,4,0,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step221091 : Forces 13 101 12 [1,0,7,0,5,4,11,3,0,10,6,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221092 : Forces 13 101 12 [1,0,7,0,5,4,0,3,11,10,6,2] [] Required := by
  refine priced 9998 [(345,p 0x1324e610728d1883122082),(689,p 0x1320e610728d1883122082),(345,p 0x1320e610728d14830e1882)] ?_
  decide +kernel

theorem step143109 : Forces 13 101 11 [1,0,7,0,5,4,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step221088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221089⟩, True.intro⟩, step221090⟩, True.intro⟩, True.intro⟩, step221091⟩, True.intro⟩, step221092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82297 : Forces 13 101 10 [1,0,7,0,5,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step143104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143105⟩, True.intro⟩, step143106⟩, True.intro⟩, True.intro⟩, step143107⟩, True.intro⟩, step143108⟩, step143109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39476 : Forces 13 101 9 [1,0,7,0,5,4,0,3,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step82297
  decide +kernel

theorem step17776 : Forces 13 101 8 [1,0,7,0,5,4,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39476
  decide +kernel

theorem step17777 : Forces 13 101 8 [1,0,0,7,5,4,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c98941924e61272883906962882),(113,p 0x32c98941920e61072883906962882),(674,p 0x32c98941320e61072883906962882),(112,p 0x1964c4a099073083945962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step17778 : Forces 13 101 8 [1,0,0,0,5,4,7,3,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c624c25252289a3082),(757,p 0x65325281248e1882),(152,p 0x65325281238a1082),(454,p 0x1525291238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17779 : Forces 13 101 8 [1,0,0,0,5,4,0,3,7,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x32629231482a49cc24e51a6962882),(727,p 0x32629231482649cc24e51a6962882),(182,p 0x32629231482649cc24e51a58e1882)] ?_
  decide +kernel

theorem step143110 : Forces 13 101 11 [1,0,0,0,5,4,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step314369 : Forces 13 101 13 [1,10,0,0,5,4,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step422465 : Forces 13 101 15 [1,10,12,0,5,4,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422466 : Forces 13 101 15 [1,10,12,14,5,4,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step422467 : Forces 13 101 15 [1,10,12,0,5,4,14,3,0,7,6,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step422468 : Forces 13 101 15 [1,10,12,0,5,4,0,3,14,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102)] ?_
  decide +kernel

theorem step384819 : Forces 13 101 14 [1,10,12,0,5,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422466⟩, True.intro⟩, True.intro⟩, step422467⟩, True.intro⟩, step422468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314370 : Forces 13 101 13 [1,10,12,0,5,4,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384819
  decide +kernel

theorem step314371 : Forces 13 101 13 [1,10,0,12,5,4,0,3,0,7,6,2] [] Required := by
  refine priced 34 [(1,p 0x64c4a0a92730939441c834618830c2),(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step314372 : Forces 13 101 13 [1,10,0,0,5,4,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314373 : Forces 13 101 13 [1,10,0,0,5,4,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221093 : Forces 13 101 12 [1,10,0,0,5,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step314369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314370⟩, step314371⟩, True.intro⟩, True.intro⟩, step314372⟩, True.intro⟩, step314373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143111 : Forces 13 101 11 [1,10,0,0,5,4,0,3,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step221093
  decide +kernel

theorem step221094 : Forces 13 101 12 [1,0,10,0,5,4,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step422469 : Forces 13 101 15 [1,11,10,0,5,4,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422470 : Forces 13 101 15 [1,11,10,14,5,4,0,3,0,7,6,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c8)] ?_
  decide +kernel

theorem step422471 : Forces 13 101 15 [1,11,10,0,5,4,14,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step422472 : Forces 13 101 15 [1,11,10,0,5,4,0,3,14,7,6,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step384820 : Forces 13 101 14 [1,11,10,0,5,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422470⟩, True.intro⟩, True.intro⟩, step422471⟩, True.intro⟩, step422472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314374 : Forces 13 101 13 [1,11,10,0,5,4,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384820
  decide +kernel

theorem step221095 : Forces 13 101 12 [1,11,10,0,5,4,0,3,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step314374
  decide +kernel

theorem step221096 : Forces 13 101 12 [1,0,10,11,5,4,0,3,0,7,6,2] [] Required := by
  refine priced 10004 [(323,p 0x64c4a0a92730839441c820e31a3082),(645,p 0x3262504c939841ca1ce4162882)] ?_
  decide +kernel

theorem step221097 : Forces 13 101 12 [1,0,10,0,5,4,11,3,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step221098 : Forces 13 101 12 [1,0,10,0,5,4,0,3,11,7,6,2] [] Required := by
  refine priced 9998 [(345,p 0x1324e610728d1883122082),(689,p 0x1320e610728d1883122082),(345,p 0x1320e610728d14830e1882)] ?_
  decide +kernel

theorem step143112 : Forces 13 101 11 [1,0,10,0,5,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step221094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221095⟩, True.intro⟩, step221096⟩, True.intro⟩, True.intro⟩, step221097⟩, True.intro⟩, step221098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143113 : Forces 13 101 11 [1,0,0,10,5,4,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143114 : Forces 13 101 11 [1,0,0,0,5,4,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143115 : Forces 13 101 11 [1,0,0,0,5,4,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82298 : Forces 13 101 10 [1,0,0,0,5,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step143110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143111⟩, step143112⟩, step143113⟩, True.intro⟩, True.intro⟩, step143114⟩, True.intro⟩, step143115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39477 : Forces 13 101 9 [1,0,0,0,5,4,0,3,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step82298
  decide +kernel

theorem step17780 : Forces 13 101 8 [1,0,0,0,5,4,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39477
  decide +kernel

theorem step8235 : Forces 13 101 7 [1,0,0,0,5,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17775⟩, step17776⟩, step17777⟩, True.intro⟩, True.intro⟩, step17778⟩, True.intro⟩, step17779⟩, step17780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3157 : Forces 13 101 6 [1,0,0,0,5,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8229⟩, step8230⟩, step8231⟩, True.intro⟩, True.intro⟩, step8232⟩, True.intro⟩, step8233⟩, step8234⟩, step8235⟩, True.intro⟩
  decide +kernel

theorem step3158 : Forces 13 101 6 [1,0,0,0,0,4,5,3,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3159 : Forces 13 101 6 [1,0,0,0,0,4,0,3,5,0,0,2] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step8236 : Forces 13 101 7 [1,0,0,0,0,4,0,3,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step39478 : Forces 13 101 9 [1,6,0,0,0,4,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82299 : Forces 13 101 10 [1,6,8,0,0,4,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82300 : Forces 13 101 10 [1,6,8,9,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143116 : Forces 13 101 11 [1,6,8,0,9,4,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143117 : Forces 13 101 11 [1,6,8,10,9,4,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143118 : Forces 13 101 11 [1,6,8,0,9,4,10,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step143119 : Forces 13 101 11 [1,6,8,0,9,4,0,3,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step143120 : Forces 13 101 11 [1,6,8,0,9,4,0,3,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step82301 : Forces 13 101 10 [1,6,8,0,9,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step143116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143117⟩, True.intro⟩, True.intro⟩, step143118⟩, True.intro⟩, step143119⟩, True.intro⟩, step143120⟩, True.intro⟩
  decide +kernel

theorem step82302 : Forces 13 101 10 [1,6,8,0,0,4,9,3,0,5,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step82303 : Forces 13 101 10 [1,6,8,0,0,4,0,3,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step82304 : Forces 13 101 10 [1,6,8,0,0,4,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step39479 : Forces 13 101 9 [1,6,8,0,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82300⟩, step82301⟩, True.intro⟩, step82302⟩, True.intro⟩, step82303⟩, True.intro⟩, step82304⟩, True.intro⟩
  decide +kernel

theorem step82305 : Forces 13 101 10 [1,6,0,8,0,4,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82306 : Forces 13 101 10 [1,6,9,8,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82307 : Forces 13 101 10 [1,6,0,8,9,4,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step143121 : Forces 13 101 11 [1,6,0,8,0,4,9,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step143122 : Forces 13 101 11 [1,6,10,8,0,4,9,3,0,5,0,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step143123 : Forces 13 101 11 [1,6,0,8,10,4,9,3,0,5,0,2] [] Required := by
  refine priced 9993 [(265,p 0x19316a326250312718930a4944a4844818840c2),(177,p 0xc98b519312818938a4984a4a34518828c2),(1151,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step143124 : Forces 13 101 11 [1,6,0,8,0,4,9,3,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step143125 : Forces 13 101 11 [1,6,0,8,0,4,9,3,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82308 : Forces 13 101 10 [1,6,0,8,0,4,9,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step143121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143122⟩, True.intro⟩, step143123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143124⟩, True.intro⟩, step143125⟩, True.intro⟩
  decide +kernel

theorem step82309 : Forces 13 101 10 [1,6,0,8,0,4,0,3,9,5,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143126 : Forces 13 101 11 [1,6,0,8,0,4,0,3,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143127 : Forces 13 101 11 [1,6,10,8,0,4,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step143128 : Forces 13 101 11 [1,6,0,8,10,4,0,3,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step143129 : Forces 13 101 11 [1,6,0,8,0,4,10,3,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step143130 : Forces 13 101 11 [1,6,0,8,0,4,0,3,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82310 : Forces 13 101 10 [1,6,0,8,0,4,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step143126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143127⟩, True.intro⟩, step143128⟩, True.intro⟩, step143129⟩, True.intro⟩, step143130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39480 : Forces 13 101 9 [1,6,0,8,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82306⟩, True.intro⟩, step82307⟩, True.intro⟩, step82308⟩, True.intro⟩, step82309⟩, True.intro⟩, step82310⟩, True.intro⟩
  decide +kernel

theorem step82311 : Forces 13 101 10 [1,6,0,0,8,4,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143131 : Forces 13 101 11 [1,6,9,0,8,4,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143132 : Forces 13 101 11 [1,6,9,10,8,4,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143133 : Forces 13 101 11 [1,6,9,0,8,4,10,3,0,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step143134 : Forces 13 101 11 [1,6,9,0,8,4,0,3,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step143135 : Forces 13 101 11 [1,6,9,0,8,4,0,3,0,5,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step82312 : Forces 13 101 10 [1,6,9,0,8,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step143131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143132⟩, True.intro⟩, True.intro⟩, step143133⟩, True.intro⟩, step143134⟩, True.intro⟩, step143135⟩, True.intro⟩
  decide +kernel

theorem step82313 : Forces 13 101 10 [1,6,0,9,8,4,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82314 : Forces 13 101 10 [1,6,0,0,8,4,9,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82315 : Forces 13 101 10 [1,6,0,0,8,4,0,3,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step143136 : Forces 13 101 11 [1,6,0,0,8,4,0,3,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143137 : Forces 13 101 11 [1,6,10,0,8,4,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step143138 : Forces 13 101 11 [1,6,0,10,8,4,0,3,0,5,9,2] [] Required := by
  refine priced 9997 [(278,p 0x64c4a0b94730939441c834618830c2),(555,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step143139 : Forces 13 101 11 [1,6,0,0,8,4,10,3,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step143140 : Forces 13 101 11 [1,6,0,0,8,4,0,3,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step82316 : Forces 13 101 10 [1,6,0,0,8,4,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step143136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143137⟩, step143138⟩, True.intro⟩, True.intro⟩, step143139⟩, True.intro⟩, step143140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39481 : Forces 13 101 9 [1,6,0,0,8,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82312⟩, step82313⟩, True.intro⟩, True.intro⟩, step82314⟩, True.intro⟩, step82315⟩, True.intro⟩, step82316⟩, True.intro⟩
  decide +kernel

theorem step39482 : Forces 13 101 9 [1,6,0,0,0,4,8,3,0,5,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940a49c524c4512c418820c2),(978,p 0x3262d454a4a04a4e44d24418820c2),(55,p 0x19316a264a5034924318818c2),(543,p 0x19316a264a503491c318818c2),(544,p 0xc5ac2108)] ?_
  decide +kernel

theorem step39483 : Forces 13 101 9 [1,6,0,0,0,4,0,3,8,5,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step82317 : Forces 13 101 10 [1,6,0,0,0,4,0,3,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82318 : Forces 13 101 10 [1,6,9,0,0,4,0,3,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step221099 : Forces 13 101 12 [1,6,0,9,0,4,0,3,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221100 : Forces 13 101 12 [1,6,11,9,0,4,0,3,0,5,8,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step221101 : Forces 13 101 12 [1,6,0,9,11,4,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step221102 : Forces 13 101 12 [1,6,0,9,0,4,11,3,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step221103 : Forces 13 101 12 [1,6,0,9,0,4,0,3,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143141 : Forces 13 101 11 [1,6,0,9,0,4,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step221099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221100⟩, True.intro⟩, step221101⟩, True.intro⟩, step221102⟩, True.intro⟩, step221103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82319 : Forces 13 101 10 [1,6,0,9,0,4,0,3,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step143141
  decide +kernel

theorem step82320 : Forces 13 101 10 [1,6,0,0,9,4,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step82321 : Forces 13 101 10 [1,6,0,0,0,4,9,3,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82322 : Forces 13 101 10 [1,6,0,0,0,4,0,3,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step39484 : Forces 13 101 9 [1,6,0,0,0,4,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step82317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82318⟩, step82319⟩, step82320⟩, True.intro⟩, step82321⟩, True.intro⟩, step82322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17781 : Forces 13 101 8 [1,6,0,0,0,4,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39479⟩, step39480⟩, step39481⟩, True.intro⟩, step39482⟩, True.intro⟩, step39483⟩, True.intro⟩, step39484⟩, True.intro⟩
  decide +kernel

theorem step8237 : Forces 13 101 7 [1,6,0,0,0,4,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17781
  decide +kernel

end Pure13L101
