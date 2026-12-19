import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8179 : Forces 13 101 7 [1,0,0,0,4,5,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc20e51e5962882),(1,p 0x1965925282641cc1ce51a4922082),(1,p 0xcb299294111ce61638e1882)] ?_
  decide +kernel

theorem step39293 : Forces 13 101 9 [1,6,0,0,4,5,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step39294 : Forces 13 101 9 [1,6,8,0,4,5,0,3,0,0,0,2] [] Required := by
  refine priced 9998 [(694,p 0x65964c4a0a92730939488c41862083102),(278,p 0x65954a4a089073073942108),(278,p 0x6554c94a039ce),(1389,p 0x325294)] ?_
  decide +kernel

theorem step39295 : Forces 13 101 9 [1,6,0,8,4,5,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39296 : Forces 13 101 9 [1,6,0,0,4,5,8,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step39297 : Forces 13 101 9 [1,6,0,0,4,5,0,3,8,0,0,2] [] Required := by
  refine priced 10000 [(111,p 0x659314918a41524e612729134618830c2),(111,p 0x659314918a41524e612728d34618830c2),(667,p 0x659314918a41524e612728d2c518828c2),(111,p 0x659314918a41324e610728d2c518828c2),(111,p 0xc94a5091c318818c2)] ?_
  decide +kernel

theorem step39298 : Forces 13 101 9 [1,6,0,0,4,5,0,3,0,8,0,2] [] Required := by
  refine priced 9998 [(476,p 0x64c5a8c98941728e614729134618830c2),(238,p 0x64c5a8c98941524e612729134618830c2),(1429,p 0xc5ac18c6),(952,p 0x5ad6)] ?_
  decide +kernel

theorem step220870 : Forces 13 101 12 [1,6,0,0,4,5,0,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314158 : Forces 13 101 13 [1,6,11,0,4,5,0,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314159 : Forces 13 101 13 [1,6,11,12,4,5,0,3,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314160 : Forces 13 101 13 [1,6,11,0,4,5,12,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step314161 : Forces 13 101 13 [1,6,11,0,4,5,0,3,12,0,8,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c520a94730939488c41862083102),(86,p 0x64a52489073083942908)] ?_
  decide +kernel

theorem step384675 : Forces 13 101 14 [1,6,11,0,4,5,0,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384676 : Forces 13 101 14 [1,6,11,13,4,5,0,3,0,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step384677 : Forces 13 101 14 [1,6,11,0,4,5,13,3,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step422393 : Forces 13 101 15 [1,6,11,0,4,5,0,3,13,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422394 : Forces 13 101 15 [1,6,11,14,4,5,0,3,13,12,8,2] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step422395 : Forces 13 101 15 [1,6,11,0,4,5,14,3,13,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384678 : Forces 13 101 14 [1,6,11,0,4,5,0,3,13,12,8,2] [] Required := by
  refine splitGap ?_ step422393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422394⟩, True.intro⟩, True.intro⟩, step422395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314162 : Forces 13 101 13 [1,6,11,0,4,5,0,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step384675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384676⟩, True.intro⟩, True.intro⟩, step384677⟩, True.intro⟩, step384678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220871 : Forces 13 101 12 [1,6,11,0,4,5,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314159⟩, True.intro⟩, True.intro⟩, step314160⟩, True.intro⟩, step314161⟩, step314162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220872 : Forces 13 101 12 [1,6,0,11,4,5,0,3,0,0,8,2] [] Required := by
  refine priced 14 [(1,p 0x1964c4a0a92730939441c844618830c2)] ?_
  decide +kernel

theorem step220873 : Forces 13 101 12 [1,6,0,0,4,5,11,3,0,0,8,2] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0624e31261892933c618830c2),(1191,p 0x653252812938d24318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step220874 : Forces 13 101 12 [1,6,0,0,4,5,0,3,11,0,8,2] [] Required := by
  refine priced 9998 [(143,p 0x19314918a41930e614729134618830c2),(571,p 0x19314918a41528e612729134618830c2),(1429,p 0xa52818c6)] ?_
  decide +kernel

theorem step314163 : Forces 13 101 13 [1,6,0,0,4,5,0,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314164 : Forces 13 101 13 [1,6,12,0,4,5,0,3,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step314165 : Forces 13 101 13 [1,6,0,12,4,5,0,3,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step314166 : Forces 13 101 13 [1,6,0,0,4,5,12,3,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step314167 : Forces 13 101 13 [1,6,0,0,4,5,0,3,12,11,8,2] [] Required := by
  refine priced 14 [(1,p 0x1728e612729134618830c2)] ?_
  decide +kernel

theorem step220875 : Forces 13 101 12 [1,6,0,0,4,5,0,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step314163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314164⟩, step314165⟩, True.intro⟩, True.intro⟩, step314166⟩, True.intro⟩, step314167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142823 : Forces 13 101 11 [1,6,0,0,4,5,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220871⟩, step220872⟩, True.intro⟩, True.intro⟩, step220873⟩, True.intro⟩, step220874⟩, step220875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82038 : Forces 13 101 10 [1,6,0,0,4,5,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142823
  decide +kernel

theorem step39299 : Forces 13 101 9 [1,6,0,0,4,5,0,3,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step82038
  decide +kernel

theorem step17658 : Forces 13 101 8 [1,6,0,0,4,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39294⟩, step39295⟩, True.intro⟩, True.intro⟩, step39296⟩, True.intro⟩, step39297⟩, step39298⟩, step39299⟩, True.intro⟩
  decide +kernel

theorem step8180 : Forces 13 101 7 [1,6,0,0,4,5,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17658
  decide +kernel

theorem step17659 : Forces 13 101 8 [1,0,6,0,4,5,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step17660 : Forces 13 101 8 [1,7,6,0,4,5,0,3,0,0,0,2] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a94730939488e41862083102),(666,p 0x6554c94a039ce),(1334,p 0x325294),(666,p 0x2e5294)] ?_
  decide +kernel

theorem step17661 : Forces 13 101 8 [1,0,6,7,4,5,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step17662 : Forces 13 101 8 [1,0,6,0,4,5,7,3,0,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32cb26250292712930d1883162882),(222,p 0x32cb26250252712930d1883162882),(126,p 0x196592d2812938d1483162882),(159,p 0x19657292812938b1483162882),(633,p 0xcb2992940910830e1882),(31,p 0x65525290e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17663 : Forces 13 101 8 [1,0,6,0,4,5,0,3,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step17664 : Forces 13 101 8 [1,0,6,0,4,5,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98941524e610728d1883162882),(666,p 0x64c5a8a94941120e610728d14830e1882),(1000,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17665 : Forces 13 101 8 [1,0,6,0,4,5,0,3,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8181 : Forces 13 101 7 [1,0,6,0,4,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17660⟩, True.intro⟩, step17661⟩, True.intro⟩, True.intro⟩, step17662⟩, True.intro⟩, step17663⟩, step17664⟩, step17665⟩, True.intro⟩
  decide +kernel

theorem step8182 : Forces 13 101 7 [1,0,0,6,4,5,0,3,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step8183 : Forces 13 101 7 [1,0,0,0,4,5,6,3,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 9 ?_
  decide +kernel

theorem step8184 : Forces 13 101 7 [1,0,0,0,4,5,0,3,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 9 ?_
  decide +kernel

theorem step17666 : Forces 13 101 8 [1,0,0,0,4,5,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step17667 : Forces 13 101 8 [1,7,0,0,4,5,0,3,0,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x64c5a8c98941728e614729134618830c2),(357,p 0x64c5a8c98941528e612729134618830c2),(1429,p 0xc5ac18c6),(1071,p 0x5ad6)] ?_
  decide +kernel

theorem step17668 : Forces 13 101 8 [1,0,7,0,4,5,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98941524e610728d1883162882),(666,p 0x64c5a8a94941120e610728d14830e1882),(1000,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17669 : Forces 13 101 8 [1,0,0,7,4,5,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step17670 : Forces 13 101 8 [1,0,0,0,4,5,7,3,0,6,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8c98940c49c624c3125268a24082),(29,p 0x64c5a8c98940c49c624c2525268a24082),(86,p 0x64c5a8c98940c49c624c25251e79e3882),(891,p 0x19316a324a5025271a4922082),(431,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17671 : Forces 13 101 8 [1,0,0,0,4,5,0,3,7,6,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step17672 : Forces 13 101 8 [1,0,0,0,4,5,0,3,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8185 : Forces 13 101 7 [1,0,0,0,4,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17667⟩, step17668⟩, step17669⟩, True.intro⟩, True.intro⟩, step17670⟩, True.intro⟩, step17671⟩, True.intro⟩, step17672⟩, True.intro⟩
  decide +kernel

theorem step17673 : Forces 13 101 8 [1,0,0,0,4,5,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step17674 : Forces 13 101 8 [1,7,0,0,4,5,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step142824 : Forces 13 101 11 [1,0,7,0,4,5,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step314168 : Forces 13 101 13 [1,10,7,0,4,5,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314169 : Forces 13 101 13 [1,10,7,12,4,5,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314170 : Forces 13 101 13 [1,10,7,0,4,5,12,3,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step314171 : Forces 13 101 13 [1,10,7,0,4,5,0,3,12,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939478c41852082902)] ?_
  decide +kernel

theorem step314172 : Forces 13 101 13 [1,10,7,0,4,5,0,3,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step220876 : Forces 13 101 12 [1,10,7,0,4,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step314168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314169⟩, True.intro⟩, True.intro⟩, step314170⟩, True.intro⟩, step314171⟩, step314172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142825 : Forces 13 101 11 [1,10,7,0,4,5,0,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step220876
  decide +kernel

theorem step142826 : Forces 13 101 11 [1,0,7,10,4,5,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step142827 : Forces 13 101 11 [1,0,7,0,4,5,10,3,0,0,6,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step142828 : Forces 13 101 11 [1,0,7,0,4,5,0,3,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step220877 : Forces 13 101 12 [1,0,7,0,4,5,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step220878 : Forces 13 101 12 [1,11,7,0,4,5,0,3,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step220879 : Forces 13 101 12 [1,0,7,11,4,5,0,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step220880 : Forces 13 101 12 [1,0,7,0,4,5,11,3,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step220881 : Forces 13 101 12 [1,0,7,0,4,5,0,3,11,10,6,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step142829 : Forces 13 101 11 [1,0,7,0,4,5,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step220877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220878⟩, True.intro⟩, step220879⟩, True.intro⟩, True.intro⟩, step220880⟩, True.intro⟩, step220881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82039 : Forces 13 101 10 [1,0,7,0,4,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142825⟩, True.intro⟩, step142826⟩, True.intro⟩, True.intro⟩, step142827⟩, True.intro⟩, step142828⟩, step142829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39300 : Forces 13 101 9 [1,0,7,0,4,5,0,3,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step82039
  decide +kernel

theorem step17675 : Forces 13 101 8 [1,0,7,0,4,5,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39300
  decide +kernel

theorem step17676 : Forces 13 101 8 [1,0,0,7,4,5,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c98941924e61272883906962882),(113,p 0x32c98941920e61072883906962882),(674,p 0x32c98941320e61072883906962882),(112,p 0x1964c4a099073083945962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step17677 : Forces 13 101 8 [1,0,0,0,4,5,7,3,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c624c25252289a3082),(757,p 0x65325281248e1882),(152,p 0x65325281238a1082),(454,p 0x1525291238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17678 : Forces 13 101 8 [1,0,0,0,4,5,0,3,7,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x32629231482a49cc24e51a6962882),(727,p 0x32629231482649cc24e51a6962882),(182,p 0x32629231482649cc24e51a58e1882)] ?_
  decide +kernel

theorem step142830 : Forces 13 101 11 [1,0,0,0,4,5,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step314173 : Forces 13 101 13 [1,10,0,0,4,5,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step422396 : Forces 13 101 15 [1,10,12,0,4,5,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422397 : Forces 13 101 15 [1,10,12,14,4,5,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step422398 : Forces 13 101 15 [1,10,12,0,4,5,14,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step422399 : Forces 13 101 15 [1,10,12,0,4,5,0,3,14,7,6,2] [] Required := by
  refine priced 10000 [(667,p 0x992730839468c41852082902),(666,p 0x2641cc20e51a2906)] ?_
  decide +kernel

theorem step384679 : Forces 13 101 14 [1,10,12,0,4,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422397⟩, True.intro⟩, True.intro⟩, step422398⟩, True.intro⟩, step422399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314174 : Forces 13 101 13 [1,10,12,0,4,5,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384679
  decide +kernel

theorem step314175 : Forces 13 101 13 [1,10,0,12,4,5,0,3,0,7,6,2] [] Required := by
  refine priced 34 [(1,p 0x64c4a0a92730939441c834618830c2),(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step314176 : Forces 13 101 13 [1,10,0,0,4,5,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step314177 : Forces 13 101 13 [1,10,0,0,4,5,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220882 : Forces 13 101 12 [1,10,0,0,4,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step314173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314174⟩, step314175⟩, True.intro⟩, True.intro⟩, step314176⟩, True.intro⟩, step314177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142831 : Forces 13 101 11 [1,10,0,0,4,5,0,3,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step220882
  decide +kernel

theorem step142832 : Forces 13 101 11 [1,0,10,0,4,5,0,3,0,7,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98941524e612729118831a3082),(2,p 0xc98941320e610728d1883122082),(4,p 0xb94941120e610728d14830e1882)] ?_
  decide +kernel

theorem step142833 : Forces 13 101 11 [1,0,0,10,4,5,0,3,0,7,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98941524e612728839069a3082)] ?_
  decide +kernel

theorem step142834 : Forces 13 101 11 [1,0,0,0,4,5,10,3,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step142835 : Forces 13 101 11 [1,0,0,0,4,5,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82040 : Forces 13 101 10 [1,0,0,0,4,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142831⟩, step142832⟩, step142833⟩, True.intro⟩, True.intro⟩, step142834⟩, True.intro⟩, step142835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39301 : Forces 13 101 9 [1,0,0,0,4,5,0,3,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step82040
  decide +kernel

theorem step17679 : Forces 13 101 8 [1,0,0,0,4,5,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39301
  decide +kernel

theorem step8186 : Forces 13 101 7 [1,0,0,0,4,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17674⟩, step17675⟩, step17676⟩, True.intro⟩, True.intro⟩, step17677⟩, True.intro⟩, step17678⟩, step17679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3148 : Forces 13 101 6 [1,0,0,0,4,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8180⟩, step8181⟩, step8182⟩, True.intro⟩, True.intro⟩, step8183⟩, True.intro⟩, step8184⟩, step8185⟩, step8186⟩, True.intro⟩
  decide +kernel

theorem step8187 : Forces 13 101 7 [1,0,0,0,4,0,5,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939320c51e5962882),(1,p 0x1965925281293911cc51a4922082),(1,p 0xcb2992940f18c51638e1882)] ?_
  decide +kernel

theorem step82041 : Forces 13 101 10 [1,6,0,0,4,0,5,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step142836 : Forces 13 101 11 [1,6,9,0,4,0,5,3,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step142837 : Forces 13 101 11 [1,6,9,10,4,0,5,3,0,0,0,2] [] Required := by
  refine priced 10002 [(556,p 0xcb2c98940b49c99062883103186),(555,p 0x65954a4a0524e4483143188),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step142838 : Forces 13 101 11 [1,6,9,0,4,10,5,3,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142839 : Forces 13 101 11 [1,6,9,0,4,0,5,3,10,0,0,2] [] Required := by
  refine priced 10007 [(313,p 0x32c98a48c520628e54a31488c41852082902),(625,p 0x1964c52462904c831478a41852082902)] ?_
  decide +kernel

theorem step142840 : Forces 13 101 11 [1,6,9,0,4,0,5,3,0,10,0,2] [] Required := by
  refine priced 9998 [(308,p 0x3262d464c4a0624e54931489041862083102),(307,p 0x3262d464c4a0624e4c931488c41852082902),(154,p 0x3262d45ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step220883 : Forces 13 101 12 [1,6,9,0,4,0,5,3,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step220884 : Forces 13 101 12 [1,6,9,11,4,0,5,3,0,0,10,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step220885 : Forces 13 101 12 [1,6,9,0,4,11,5,3,0,0,10,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step220886 : Forces 13 101 12 [1,6,9,0,4,0,5,3,11,0,10,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468a41852082902),(1,p 0x63182108)] ?_
  decide +kernel

theorem step384680 : Forces 13 101 14 [1,6,9,0,4,0,5,3,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384681 : Forces 13 101 14 [1,6,9,13,4,0,5,3,0,11,10,2] [] Required := by
  refine priced 5001 [(469,p 0x64b4a0524e4483143988),(156,p 0x54a4a04a4e4483143988)] ?_
  decide +kernel

theorem step384682 : Forces 13 101 14 [1,6,9,0,4,13,5,3,0,11,10,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step384683 : Forces 13 101 14 [1,6,9,0,4,0,5,3,13,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step314178 : Forces 13 101 13 [1,6,9,0,4,0,5,3,0,11,10,2] [] Required := by
  refine splitGap ?_ step384680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384681⟩, True.intro⟩, step384682⟩, True.intro⟩, True.intro⟩, step384683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220887 : Forces 13 101 12 [1,6,9,0,4,0,5,3,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step314178
  decide +kernel

theorem step142841 : Forces 13 101 11 [1,6,9,0,4,0,5,3,0,0,10,2] [] Required := by
  refine splitGap ?_ step220883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220884⟩, True.intro⟩, step220885⟩, True.intro⟩, True.intro⟩, step220886⟩, step220887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82042 : Forces 13 101 10 [1,6,9,0,4,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step142836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142837⟩, True.intro⟩, step142838⟩, True.intro⟩, True.intro⟩, step142839⟩, step142840⟩, step142841⟩, True.intro⟩
  decide +kernel

theorem step82043 : Forces 13 101 10 [1,6,0,9,4,0,5,3,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964c4a05a4e4c8314418834518828c2),(527,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step82044 : Forces 13 101 10 [1,6,0,0,4,9,5,3,0,0,0,2] [] Required := by
  refine priced 5002 [(151,p 0x65964c4a0624e31261492934c818840c2),(43,p 0x65964c4a0624e31261492932c518828c2),(582,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step82045 : Forces 13 101 10 [1,6,0,0,4,0,5,3,9,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x659314918a40c51c992629134518828c2),(1667,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step142842 : Forces 13 101 11 [1,6,0,0,4,0,5,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step142843 : Forces 13 101 11 [1,6,10,0,4,0,5,3,0,9,0,2] [] Required := by
  refine priced 9998 [(308,p 0x3262d464c4a0624e54931489041862083102),(307,p 0x3262d464c4a0624e4c931488c41852082902),(154,p 0x3262d45ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step142844 : Forces 13 101 11 [1,6,0,10,4,0,5,3,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step142845 : Forces 13 101 11 [1,6,0,0,4,10,5,3,0,9,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142846 : Forces 13 101 11 [1,6,0,0,4,0,5,3,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step220888 : Forces 13 101 12 [1,6,0,0,4,0,5,3,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step384684 : Forces 13 101 14 [1,6,11,0,4,0,5,3,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384685 : Forces 13 101 14 [1,6,11,13,4,0,5,3,0,9,10,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step384686 : Forces 13 101 14 [1,6,11,0,4,13,5,3,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step384687 : Forces 13 101 14 [1,6,11,0,4,0,5,3,13,9,10,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step314179 : Forces 13 101 13 [1,6,11,0,4,0,5,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step384684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384685⟩, True.intro⟩, step384686⟩, True.intro⟩, True.intro⟩, step384687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220889 : Forces 13 101 12 [1,6,11,0,4,0,5,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step314179
  decide +kernel

theorem step220890 : Forces 13 101 12 [1,6,0,11,4,0,5,3,0,9,10,2] [] Required := by
  refine priced 49 [(2,p 0x64c4a0624e4c831441883c518828c2),(1,p 0x64a4a0524e44831441882c518828c2),(1,p 0x64a4a0524e44831439882c518828c2),(1,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step220891 : Forces 13 101 12 [1,6,0,0,4,11,5,3,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step220892 : Forces 13 101 12 [1,6,0,0,4,0,5,3,11,9,10,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step142847 : Forces 13 101 11 [1,6,0,0,4,0,5,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step220888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220889⟩, step220890⟩, True.intro⟩, step220891⟩, True.intro⟩, True.intro⟩, step220892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82046 : Forces 13 101 10 [1,6,0,0,4,0,5,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step142842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142843⟩, step142844⟩, True.intro⟩, step142845⟩, True.intro⟩, True.intro⟩, step142846⟩, True.intro⟩, step142847⟩, True.intro⟩
  decide +kernel

theorem step142848 : Forces 13 101 11 [1,6,0,0,4,0,5,3,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314180 : Forces 13 101 13 [1,6,10,0,4,0,5,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314181 : Forces 13 101 13 [1,6,10,12,4,0,5,3,0,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step314182 : Forces 13 101 13 [1,6,10,0,4,12,5,3,0,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step314183 : Forces 13 101 13 [1,6,10,0,4,0,5,3,12,0,9,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e54931488c41852082902)] ?_
  decide +kernel

theorem step384688 : Forces 13 101 14 [1,6,10,0,4,0,5,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384689 : Forces 13 101 14 [1,6,10,13,4,0,5,3,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step384690 : Forces 13 101 14 [1,6,10,0,4,13,5,3,0,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step384691 : Forces 13 101 14 [1,6,10,0,4,0,5,3,13,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step314184 : Forces 13 101 13 [1,6,10,0,4,0,5,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step384688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384689⟩, True.intro⟩, step384690⟩, True.intro⟩, True.intro⟩, step384691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220893 : Forces 13 101 12 [1,6,10,0,4,0,5,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step314180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314181⟩, True.intro⟩, step314182⟩, True.intro⟩, True.intro⟩, step314183⟩, step314184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142849 : Forces 13 101 11 [1,6,10,0,4,0,5,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step220893
  decide +kernel

theorem step142850 : Forces 13 101 11 [1,6,0,10,4,0,5,3,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a05a4e4c831441883c518828c2),(834,p 0xa52818c6)] ?_
  decide +kernel

theorem step142851 : Forces 13 101 11 [1,6,0,0,4,10,5,3,0,0,9,2] [] Required := by
  refine priced 9996 [(185,p 0x1964c4a0624e31261892954c818840c2),(185,p 0x1964c4a0624e292614929344618830c2),(1297,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step142852 : Forces 13 101 11 [1,6,0,0,4,0,5,3,10,0,9,2] [] Required := by
  refine priced 50 [(1,p 0x19314918a40a51c992629134518828c2),(4,p 0x19314918a40a51c992628d2c518828c2),(2,p 0x18c61218c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step314185 : Forces 13 101 13 [1,6,0,0,4,0,5,3,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314186 : Forces 13 101 13 [1,6,12,0,4,0,5,3,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step314187 : Forces 13 101 13 [1,6,0,12,4,0,5,3,0,10,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e4c8314418834518828c2),(1,p 0x64a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step314188 : Forces 13 101 13 [1,6,0,0,4,12,5,3,0,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step314189 : Forces 13 101 13 [1,6,0,0,4,0,5,3,12,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step220894 : Forces 13 101 12 [1,6,0,0,4,0,5,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step314185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314186⟩, step314187⟩, True.intro⟩, step314188⟩, True.intro⟩, True.intro⟩, step314189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142853 : Forces 13 101 11 [1,6,0,0,4,0,5,3,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step220894
  decide +kernel

theorem step82047 : Forces 13 101 10 [1,6,0,0,4,0,5,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step142848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142849⟩, step142850⟩, True.intro⟩, step142851⟩, True.intro⟩, True.intro⟩, step142852⟩, step142853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39302 : Forces 13 101 9 [1,6,0,0,4,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step82041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82042⟩, step82043⟩, True.intro⟩, step82044⟩, True.intro⟩, True.intro⟩, step82045⟩, step82046⟩, step82047⟩, True.intro⟩
  decide +kernel

theorem step17680 : Forces 13 101 8 [1,6,0,0,4,0,5,3,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step39302
  decide +kernel

theorem step8188 : Forces 13 101 7 [1,6,0,0,4,0,5,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17680
  decide +kernel

theorem step8189 : Forces 13 101 7 [1,0,6,0,4,0,5,3,0,0,0,2] [] Required := by
  refine priced 10003 [(625,p 0xcb2c98940c49c99262911c83162882),(313,p 0xcb2a92940949c890628b1483122082),(1250,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step8190 : Forces 13 101 7 [1,0,0,6,4,0,5,3,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2c96940a49c89062883105962882)] ?_
  decide +kernel

theorem step8191 : Forces 13 101 7 [1,0,0,0,4,6,5,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25261e5962882),(1,p 0x32cb24a5025271a4922082),(1,p 0x1965325281638e1882)] ?_
  decide +kernel

theorem step8192 : Forces 13 101 7 [1,0,0,0,4,0,5,3,6,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8193 : Forces 13 101 7 [1,0,0,0,4,0,5,3,0,6,0,2] [] Required := by
  refine priced 10001 [(106,p 0xc98b519312818939528c52289e3882),(532,p 0xc98b519312818939324c5227962882),(107,p 0xc98b519292814939120c5225962882),(1489,p 0xc5ac38a1082),(319,p 0xa1082)] ?_
  decide +kernel

theorem step8194 : Forces 13 101 7 [1,0,0,0,4,0,5,3,0,0,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3149 : Forces 13 101 6 [1,0,0,0,4,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8188⟩, step8189⟩, step8190⟩, True.intro⟩, step8191⟩, True.intro⟩, True.intro⟩, step8192⟩, step8193⟩, step8194⟩, True.intro⟩
  decide +kernel

theorem step3150 : Forces 13 101 6 [1,0,0,0,4,0,0,3,5,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step8195 : Forces 13 101 7 [1,0,0,0,4,0,0,3,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
