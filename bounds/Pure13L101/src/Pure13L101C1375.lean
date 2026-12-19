import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39232 : Forces 13 101 9 [1,5,0,0,4,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step81965 : Forces 13 101 10 [1,5,8,0,4,0,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81966 : Forces 13 101 10 [1,5,8,9,4,0,0,3,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step81967 : Forces 13 101 10 [1,5,8,0,4,9,0,3,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step142739 : Forces 13 101 11 [1,5,8,0,4,0,9,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142740 : Forces 13 101 11 [1,5,8,10,4,0,9,3,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step142741 : Forces 13 101 11 [1,5,8,0,4,10,9,3,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step142742 : Forces 13 101 11 [1,5,8,0,4,0,9,3,10,7,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step142743 : Forces 13 101 11 [1,5,8,0,4,0,9,3,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81968 : Forces 13 101 10 [1,5,8,0,4,0,9,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142740⟩, True.intro⟩, step142741⟩, True.intro⟩, True.intro⟩, step142742⟩, True.intro⟩, step142743⟩, True.intro⟩
  decide +kernel

theorem step81969 : Forces 13 101 10 [1,5,8,0,4,0,0,3,9,7,0,2] [] Required := by
  refine priced 10000 [(882,p 0x3262d4316918b4154c831468c41852082902),(294,p 0xc98b5113c63142908),(295,p 0xc98b5113463142908),(294,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step142744 : Forces 13 101 11 [1,5,8,0,4,0,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step142745 : Forces 13 101 11 [1,5,8,10,4,0,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step142746 : Forces 13 101 11 [1,5,8,0,4,10,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step142747 : Forces 13 101 11 [1,5,8,0,4,0,10,3,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142748 : Forces 13 101 11 [1,5,8,0,4,0,0,3,10,7,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step81970 : Forces 13 101 10 [1,5,8,0,4,0,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142745⟩, True.intro⟩, step142746⟩, step142747⟩, True.intro⟩, step142748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39233 : Forces 13 101 9 [1,5,8,0,4,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81966⟩, True.intro⟩, step81967⟩, step81968⟩, True.intro⟩, step81969⟩, True.intro⟩, step81970⟩, True.intro⟩
  decide +kernel

theorem step39234 : Forces 13 101 9 [1,5,0,8,4,0,0,3,0,7,0,2] [] Required := by
  refine priced 61 [(2,p 0x64c5a8c9894154c8314418834618830c2),(1,p 0x64c5a8c989415448314418834518828c2),(2,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x64c5a8c96941544831439882c518828c2),(1,p 0x316b22318c)] ?_
  decide +kernel

theorem step81971 : Forces 13 101 10 [1,5,0,0,4,8,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142749 : Forces 13 101 11 [1,5,9,0,4,8,0,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142750 : Forces 13 101 11 [1,5,9,10,4,8,0,3,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142751 : Forces 13 101 11 [1,5,9,0,4,8,10,3,0,7,0,2] [] Required := by
  refine priced 9992 [(265,p 0x19316a326250312718930a49499041882084102),(177,p 0x19316a326250312714930949488c41852082902),(1151,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step142752 : Forces 13 101 11 [1,5,9,0,4,8,0,3,10,7,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step142753 : Forces 13 101 11 [1,5,9,0,4,8,0,3,0,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step81972 : Forces 13 101 10 [1,5,9,0,4,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142750⟩, True.intro⟩, True.intro⟩, step142751⟩, True.intro⟩, step142752⟩, True.intro⟩, step142753⟩, True.intro⟩
  decide +kernel

theorem step81973 : Forces 13 101 10 [1,5,0,9,4,8,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81974 : Forces 13 101 10 [1,5,0,0,4,8,9,3,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step81975 : Forces 13 101 10 [1,5,0,0,4,8,0,3,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step142754 : Forces 13 101 11 [1,5,0,0,4,8,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142755 : Forces 13 101 11 [1,5,10,0,4,8,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step142756 : Forces 13 101 11 [1,5,0,10,4,8,0,3,0,7,9,2] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142757 : Forces 13 101 11 [1,5,0,0,4,8,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step142758 : Forces 13 101 11 [1,5,0,0,4,8,0,3,10,7,9,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step81976 : Forces 13 101 10 [1,5,0,0,4,8,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142755⟩, step142756⟩, True.intro⟩, True.intro⟩, step142757⟩, True.intro⟩, step142758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39235 : Forces 13 101 9 [1,5,0,0,4,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81972⟩, step81973⟩, True.intro⟩, True.intro⟩, step81974⟩, True.intro⟩, step81975⟩, True.intro⟩, step81976⟩, True.intro⟩
  decide +kernel

theorem step81977 : Forces 13 101 10 [1,5,0,0,4,0,8,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step142759 : Forces 13 101 11 [1,5,9,0,4,0,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142760 : Forces 13 101 11 [1,5,9,10,4,0,8,3,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142761 : Forces 13 101 11 [1,5,9,0,4,10,8,3,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step142762 : Forces 13 101 11 [1,5,9,0,4,0,8,3,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step384631 : Forces 13 101 14 [1,5,9,0,4,0,8,3,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384632 : Forces 13 101 14 [1,5,9,13,4,0,8,3,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step384633 : Forces 13 101 14 [1,5,9,0,4,13,8,3,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step384634 : Forces 13 101 14 [1,5,9,0,4,0,8,3,13,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step314127 : Forces 13 101 13 [1,5,9,0,4,0,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step384631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384632⟩, True.intro⟩, step384633⟩, True.intro⟩, True.intro⟩, step384634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220814 : Forces 13 101 12 [1,5,9,0,4,0,8,3,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step314127
  decide +kernel

theorem step142763 : Forces 13 101 11 [1,5,9,0,4,0,8,3,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step220814
  decide +kernel

theorem step81978 : Forces 13 101 10 [1,5,9,0,4,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142760⟩, True.intro⟩, step142761⟩, True.intro⟩, True.intro⟩, step142762⟩, True.intro⟩, step142763⟩, True.intro⟩
  decide +kernel

theorem step81979 : Forces 13 101 10 [1,5,0,9,4,0,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step81980 : Forces 13 101 10 [1,5,0,0,4,9,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step81981 : Forces 13 101 10 [1,5,0,0,4,0,8,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step81982 : Forces 13 101 10 [1,5,0,0,4,0,8,3,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39236 : Forces 13 101 9 [1,5,0,0,4,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81978⟩, step81979⟩, True.intro⟩, step81980⟩, True.intro⟩, True.intro⟩, step81981⟩, True.intro⟩, step81982⟩, True.intro⟩
  decide +kernel

theorem step39237 : Forces 13 101 9 [1,5,0,0,4,0,0,3,8,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step81983 : Forces 13 101 10 [1,5,0,0,4,0,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step81984 : Forces 13 101 10 [1,5,9,0,4,0,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step81985 : Forces 13 101 10 [1,5,0,9,4,0,0,3,0,7,8,2] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step220815 : Forces 13 101 12 [1,5,0,0,4,9,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220816 : Forces 13 101 12 [1,5,11,0,4,9,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220817 : Forces 13 101 12 [1,5,0,11,4,9,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step314128 : Forces 13 101 13 [1,5,0,0,4,9,11,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step314129 : Forces 13 101 13 [1,5,12,0,4,9,11,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450735 : Forces 13 101 19 [1,5,0,12,4,9,11,3,0,7,8,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450736 : Forces 13 101 19 [1,5,18,12,4,9,11,3,0,7,8,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450737 : Forces 13 101 19 [1,5,0,12,4,9,11,3,18,7,8,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step450090 : Forces 13 101 18 [1,5,0,12,4,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step450735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447720 : Forces 13 101 17 [1,5,0,12,4,9,11,3,0,7,8,2] [] Required := by
  refine advance 9 12 ?_ step450090
  decide +kernel

theorem step440305 : Forces 13 101 16 [1,5,0,12,4,9,11,3,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step447720
  decide +kernel

theorem step422378 : Forces 13 101 15 [1,5,0,12,4,9,11,3,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step440305
  decide +kernel

theorem step384635 : Forces 13 101 14 [1,5,0,12,4,9,11,3,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step422378
  decide +kernel

theorem step314130 : Forces 13 101 13 [1,5,0,12,4,9,11,3,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step384635
  decide +kernel

theorem step314131 : Forces 13 101 13 [1,5,0,0,4,9,11,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220818 : Forces 13 101 12 [1,5,0,0,4,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step314128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314129⟩, step314130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220819 : Forces 13 101 12 [1,5,0,0,4,9,0,3,11,7,8,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step142764 : Forces 13 101 11 [1,5,0,0,4,9,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220816⟩, step220817⟩, True.intro⟩, True.intro⟩, step220818⟩, True.intro⟩, step220819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81986 : Forces 13 101 10 [1,5,0,0,4,9,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142764
  decide +kernel

theorem step220820 : Forces 13 101 12 [1,5,0,0,4,0,9,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220821 : Forces 13 101 12 [1,5,11,0,4,0,9,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220822 : Forces 13 101 12 [1,5,0,11,4,0,9,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220823 : Forces 13 101 12 [1,5,0,0,4,11,9,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step220824 : Forces 13 101 12 [1,5,0,0,4,0,9,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142765 : Forces 13 101 11 [1,5,0,0,4,0,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220821⟩, step220822⟩, True.intro⟩, step220823⟩, True.intro⟩, True.intro⟩, step220824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81987 : Forces 13 101 10 [1,5,0,0,4,0,9,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142765
  decide +kernel

theorem step81988 : Forces 13 101 10 [1,5,0,0,4,0,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step39238 : Forces 13 101 9 [1,5,0,0,4,0,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81984⟩, step81985⟩, True.intro⟩, step81986⟩, step81987⟩, True.intro⟩, step81988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17627 : Forces 13 101 8 [1,5,0,0,4,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39233⟩, step39234⟩, True.intro⟩, step39235⟩, step39236⟩, True.intro⟩, step39237⟩, True.intro⟩, step39238⟩, True.intro⟩
  decide +kernel

theorem step39239 : Forces 13 101 9 [1,5,0,0,4,0,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142766 : Forces 13 101 11 [1,5,8,0,4,0,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step142767 : Forces 13 101 11 [1,5,8,10,4,0,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step142768 : Forces 13 101 11 [1,5,8,0,4,10,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step142769 : Forces 13 101 11 [1,5,8,0,4,0,10,3,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142770 : Forces 13 101 11 [1,5,8,0,4,0,0,3,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step142771 : Forces 13 101 11 [1,5,8,0,4,0,0,3,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step81989 : Forces 13 101 10 [1,5,8,0,4,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142767⟩, True.intro⟩, step142768⟩, step142769⟩, True.intro⟩, step142770⟩, step142771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39240 : Forces 13 101 9 [1,5,8,0,4,0,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81989
  decide +kernel

theorem step39241 : Forces 13 101 9 [1,5,0,8,4,0,0,3,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step142772 : Forces 13 101 11 [1,5,0,0,4,8,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220825 : Forces 13 101 12 [1,5,10,0,4,8,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step220826 : Forces 13 101 12 [1,5,10,11,4,8,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step220827 : Forces 13 101 12 [1,5,10,0,4,8,11,3,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step384636 : Forces 13 101 14 [1,5,10,0,4,8,0,3,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384637 : Forces 13 101 14 [1,5,10,13,4,8,0,3,11,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c52462904c939841ca),(1667,p 0xa52841ce)] ?_
  decide +kernel

theorem step384638 : Forces 13 101 14 [1,5,10,0,4,8,13,3,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step450091 : Forces 13 101 18 [1,5,10,0,4,8,0,3,11,13,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450092 : Forces 13 101 18 [1,5,10,17,4,8,0,3,11,13,7,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step450093 : Forces 13 101 18 [1,5,10,0,4,8,17,3,11,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step447721 : Forces 13 101 17 [1,5,10,0,4,8,0,3,11,13,7,2] [] Required := by
  refine splitGap ?_ step450091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450092⟩, True.intro⟩, True.intro⟩, step450093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440306 : Forces 13 101 16 [1,5,10,0,4,8,0,3,11,13,7,2] [] Required := by
  refine advance 0 3 ?_ step447721
  decide +kernel

theorem step422379 : Forces 13 101 15 [1,5,10,0,4,8,0,3,11,13,7,2] [] Required := by
  refine advance 1 3 ?_ step440306
  decide +kernel

theorem step384639 : Forces 13 101 14 [1,5,10,0,4,8,0,3,11,13,7,2] [] Required := by
  refine advance 7 9 ?_ step422379
  decide +kernel

theorem step314132 : Forces 13 101 13 [1,5,10,0,4,8,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step384636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384637⟩, True.intro⟩, True.intro⟩, step384638⟩, True.intro⟩, True.intro⟩, step384639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220828 : Forces 13 101 12 [1,5,10,0,4,8,0,3,11,0,7,2] [] Required := by
  refine advance 4 6 ?_ step314132
  decide +kernel

theorem step384640 : Forces 13 101 14 [1,5,10,0,4,8,0,3,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384641 : Forces 13 101 14 [1,5,10,13,4,8,0,3,0,11,7,2] [] Required := by
  refine priced 9999 [(833,p 0x64c4a0992730839439c8),(834,p 0x1325282239cc)] ?_
  decide +kernel

theorem step384642 : Forces 13 101 14 [1,5,10,0,4,8,13,3,0,11,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384643 : Forces 13 101 14 [1,5,10,0,4,8,0,3,13,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step314133 : Forces 13 101 13 [1,5,10,0,4,8,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step384640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384641⟩, True.intro⟩, True.intro⟩, step384642⟩, True.intro⟩, step384643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220829 : Forces 13 101 12 [1,5,10,0,4,8,0,3,0,11,7,2] [] Required := by
  refine advance 4 6 ?_ step314133
  decide +kernel

theorem step142773 : Forces 13 101 11 [1,5,10,0,4,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step220825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220826⟩, True.intro⟩, True.intro⟩, step220827⟩, True.intro⟩, step220828⟩, step220829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142774 : Forces 13 101 11 [1,5,0,10,4,8,0,3,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730839441c834618830c2),(454,p 0x1964c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142775 : Forces 13 101 11 [1,5,0,0,4,8,10,3,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612929134518828c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step220830 : Forces 13 101 12 [1,5,0,0,4,8,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step422380 : Forces 13 101 15 [1,5,11,0,4,8,0,3,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422381 : Forces 13 101 15 [1,5,11,14,4,8,0,3,10,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step422382 : Forces 13 101 15 [1,5,11,0,4,8,14,3,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step440307 : Forces 13 101 16 [1,5,11,0,4,8,0,3,10,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440308 : Forces 13 101 16 [1,5,11,15,4,8,0,3,10,14,7,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step440309 : Forces 13 101 16 [1,5,11,0,4,8,15,3,10,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step422383 : Forces 13 101 15 [1,5,11,0,4,8,0,3,10,14,7,2] [] Required := by
  refine splitGap ?_ step440307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440308⟩, True.intro⟩, True.intro⟩, step440309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384644 : Forces 13 101 14 [1,5,11,0,4,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step422380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422381⟩, True.intro⟩, True.intro⟩, step422382⟩, True.intro⟩, True.intro⟩, step422383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314134 : Forces 13 101 13 [1,5,11,0,4,8,0,3,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step384644
  decide +kernel

theorem step220831 : Forces 13 101 12 [1,5,11,0,4,8,0,3,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step314134
  decide +kernel

theorem step220832 : Forces 13 101 12 [1,5,0,11,4,8,0,3,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839441c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2)] ?_
  decide +kernel

theorem step220833 : Forces 13 101 12 [1,5,0,0,4,8,11,3,10,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x326292314814a39134518828c2),(715,p 0xc94a48b1c318818c2),(714,p 0x18c6)] ?_
  decide +kernel

theorem step422384 : Forces 13 101 15 [1,5,0,0,4,8,0,3,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step422385 : Forces 13 101 15 [1,5,14,0,4,8,0,3,10,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step422386 : Forces 13 101 15 [1,5,0,14,4,8,0,3,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step422387 : Forces 13 101 15 [1,5,0,0,4,8,14,3,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step384645 : Forces 13 101 14 [1,5,0,0,4,8,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step422384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422385⟩, step422386⟩, True.intro⟩, True.intro⟩, step422387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314135 : Forces 13 101 13 [1,5,0,0,4,8,0,3,10,11,7,2] [] Required := by
  refine advance 7 9 ?_ step384645
  decide +kernel

theorem step220834 : Forces 13 101 12 [1,5,0,0,4,8,0,3,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step314135
  decide +kernel

theorem step142776 : Forces 13 101 11 [1,5,0,0,4,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step220830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220831⟩, step220832⟩, True.intro⟩, True.intro⟩, step220833⟩, True.intro⟩, True.intro⟩, step220834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220835 : Forces 13 101 12 [1,5,0,0,4,8,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220836 : Forces 13 101 12 [1,5,11,0,4,8,0,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step220837 : Forces 13 101 12 [1,5,0,11,4,8,0,3,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step220838 : Forces 13 101 12 [1,5,0,0,4,8,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step384646 : Forces 13 101 14 [1,5,0,0,4,8,0,3,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step384647 : Forces 13 101 14 [1,5,13,0,4,8,0,3,11,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384648 : Forces 13 101 14 [1,5,0,13,4,8,0,3,11,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step384649 : Forces 13 101 14 [1,5,0,0,4,8,13,3,11,10,7,2] [] Required := by
  refine collision 4 8 8 11 28 ?_
  decide +kernel

theorem step314136 : Forces 13 101 13 [1,5,0,0,4,8,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step384646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384647⟩, step384648⟩, True.intro⟩, True.intro⟩, step384649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220839 : Forces 13 101 12 [1,5,0,0,4,8,0,3,11,10,7,2] [] Required := by
  refine advance 4 6 ?_ step314136
  decide +kernel

theorem step142777 : Forces 13 101 11 [1,5,0,0,4,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step220835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220836⟩, step220837⟩, True.intro⟩, True.intro⟩, step220838⟩, True.intro⟩, step220839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81990 : Forces 13 101 10 [1,5,0,0,4,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142773⟩, step142774⟩, True.intro⟩, True.intro⟩, step142775⟩, True.intro⟩, step142776⟩, step142777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39242 : Forces 13 101 9 [1,5,0,0,4,8,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81990
  decide +kernel

theorem step142778 : Forces 13 101 11 [1,5,0,0,4,0,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314137 : Forces 13 101 13 [1,5,10,0,4,0,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314138 : Forces 13 101 13 [1,5,10,12,4,0,8,3,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step314139 : Forces 13 101 13 [1,5,10,0,4,12,8,3,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step314140 : Forces 13 101 13 [1,5,10,0,4,0,8,3,12,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step384650 : Forces 13 101 14 [1,5,10,0,4,0,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422388 : Forces 13 101 15 [1,5,10,13,4,0,8,3,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422389 : Forces 13 101 15 [1,5,10,13,4,14,8,3,0,12,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step422390 : Forces 13 101 15 [1,5,10,13,4,0,8,3,14,12,7,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step384651 : Forces 13 101 14 [1,5,10,13,4,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step422388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422389⟩, True.intro⟩, True.intro⟩, step422390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384652 : Forces 13 101 14 [1,5,10,0,4,13,8,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step384653 : Forces 13 101 14 [1,5,10,0,4,0,8,3,13,12,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step314141 : Forces 13 101 13 [1,5,10,0,4,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step384650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384651⟩, True.intro⟩, step384652⟩, True.intro⟩, True.intro⟩, step384653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220840 : Forces 13 101 12 [1,5,10,0,4,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step314137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314138⟩, True.intro⟩, step314139⟩, True.intro⟩, True.intro⟩, step314140⟩, step314141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142779 : Forces 13 101 11 [1,5,10,0,4,0,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step220840
  decide +kernel

theorem step314142 : Forces 13 101 13 [1,5,0,10,4,0,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384654 : Forces 13 101 14 [1,5,12,10,4,0,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384655 : Forces 13 101 14 [1,5,12,10,4,13,8,3,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 28 ?_
  decide +kernel

theorem step440310 : Forces 13 101 16 [1,5,12,10,4,0,8,3,13,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step440311 : Forces 13 101 16 [1,5,12,10,4,15,8,3,13,0,7,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step440312 : Forces 13 101 16 [1,5,12,10,4,0,8,3,13,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step422391 : Forces 13 101 15 [1,5,12,10,4,0,8,3,13,0,7,2] [] Required := by
  refine splitGap ?_ step440310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384656 : Forces 13 101 14 [1,5,12,10,4,0,8,3,13,0,7,2] [] Required := by
  refine advance 3 5 ?_ step422391
  decide +kernel

theorem step384657 : Forces 13 101 14 [1,5,12,10,4,0,8,3,0,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step314143 : Forces 13 101 13 [1,5,12,10,4,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step384654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384655⟩, True.intro⟩, True.intro⟩, step384656⟩, step384657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314144 : Forces 13 101 13 [1,5,0,10,4,12,8,3,0,0,7,2] [] Required := by
  refine priced 49 [(4,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1954a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step314145 : Forces 13 101 13 [1,5,0,10,4,0,8,3,12,0,7,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step384658 : Forces 13 101 14 [1,5,0,10,4,0,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384659 : Forces 13 101 14 [1,5,13,10,4,0,8,3,0,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step384660 : Forces 13 101 14 [1,5,0,10,4,13,8,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step384661 : Forces 13 101 14 [1,5,0,10,4,0,8,3,13,12,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step314146 : Forces 13 101 13 [1,5,0,10,4,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step384658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384659⟩, True.intro⟩, True.intro⟩, step384660⟩, True.intro⟩, True.intro⟩, step384661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220841 : Forces 13 101 12 [1,5,0,10,4,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step314142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314143⟩, True.intro⟩, True.intro⟩, step314144⟩, True.intro⟩, True.intro⟩, step314145⟩, step314146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142780 : Forces 13 101 11 [1,5,0,10,4,0,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step220841
  decide +kernel

theorem step142781 : Forces 13 101 11 [1,5,0,0,4,10,8,3,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938d1c318818c2)] ?_
  decide +kernel

theorem step142782 : Forces 13 101 11 [1,5,0,0,4,0,8,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x19314918a40a51c992629134518828c2),(4,p 0x19314918a40a51c992628d2c518828c2),(2,p 0x18c61218c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step314147 : Forces 13 101 13 [1,5,0,0,4,0,8,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314148 : Forces 13 101 13 [1,5,12,0,4,0,8,3,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384662 : Forces 13 101 14 [1,5,0,12,4,0,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384663 : Forces 13 101 14 [1,5,13,12,4,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384664 : Forces 13 101 14 [1,5,0,12,4,13,8,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step384665 : Forces 13 101 14 [1,5,0,12,4,0,8,3,13,10,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step314149 : Forces 13 101 13 [1,5,0,12,4,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step384662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384663⟩, True.intro⟩, True.intro⟩, step384664⟩, True.intro⟩, True.intro⟩, step384665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384666 : Forces 13 101 14 [1,5,0,0,4,12,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step384667 : Forces 13 101 14 [1,5,13,0,4,12,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384668 : Forces 13 101 14 [1,5,0,13,4,12,8,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step384669 : Forces 13 101 14 [1,5,0,0,4,12,8,3,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step314150 : Forces 13 101 13 [1,5,0,0,4,12,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step384666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384667⟩, step384668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314151 : Forces 13 101 13 [1,5,0,0,4,0,8,3,12,10,7,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step220842 : Forces 13 101 12 [1,5,0,0,4,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step314147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314148⟩, step314149⟩, True.intro⟩, step314150⟩, True.intro⟩, True.intro⟩, step314151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142783 : Forces 13 101 11 [1,5,0,0,4,0,8,3,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step220842
  decide +kernel

theorem step81991 : Forces 13 101 10 [1,5,0,0,4,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142779⟩, step142780⟩, True.intro⟩, step142781⟩, True.intro⟩, True.intro⟩, step142782⟩, step142783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39243 : Forces 13 101 9 [1,5,0,0,4,0,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81991
  decide +kernel

theorem step39244 : Forces 13 101 9 [1,5,0,0,4,0,0,3,8,0,7,2] [] Required := by
  refine priced 10004 [(114,p 0x32629231482a992629134618830c2),(227,p 0x32629231482a992628d34518828c2),(454,p 0x32629231482a992628d2c518828c2),(228,p 0x326292314826990628d2c518828c2),(227,p 0x631818c6)] ?_
  decide +kernel

theorem step142784 : Forces 13 101 11 [1,5,0,0,4,0,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142785 : Forces 13 101 11 [1,5,10,0,4,0,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step220843 : Forces 13 101 12 [1,5,0,10,4,0,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220844 : Forces 13 101 12 [1,5,11,10,4,0,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220845 : Forces 13 101 12 [1,5,0,10,4,11,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step220846 : Forces 13 101 12 [1,5,0,10,4,0,11,3,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step220847 : Forces 13 101 12 [1,5,0,10,4,0,0,3,11,8,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step142786 : Forces 13 101 11 [1,5,0,10,4,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220844⟩, True.intro⟩, True.intro⟩, step220845⟩, step220846⟩, True.intro⟩, step220847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220848 : Forces 13 101 12 [1,5,0,0,4,10,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220849 : Forces 13 101 12 [1,5,11,0,4,10,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220850 : Forces 13 101 12 [1,5,0,11,4,10,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220851 : Forces 13 101 12 [1,5,0,0,4,10,11,3,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step220852 : Forces 13 101 12 [1,5,0,0,4,10,0,3,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step142787 : Forces 13 101 11 [1,5,0,0,4,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220849⟩, step220850⟩, True.intro⟩, True.intro⟩, step220851⟩, True.intro⟩, step220852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220853 : Forces 13 101 12 [1,5,0,0,4,0,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220854 : Forces 13 101 12 [1,5,11,0,4,0,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220855 : Forces 13 101 12 [1,5,0,11,4,0,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220856 : Forces 13 101 12 [1,5,0,0,4,11,10,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step220857 : Forces 13 101 12 [1,5,0,0,4,0,10,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142788 : Forces 13 101 11 [1,5,0,0,4,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220854⟩, step220855⟩, True.intro⟩, step220856⟩, True.intro⟩, True.intro⟩, step220857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142789 : Forces 13 101 11 [1,5,0,0,4,0,0,3,10,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step81992 : Forces 13 101 10 [1,5,0,0,4,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step142784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142785⟩, step142786⟩, True.intro⟩, step142787⟩, step142788⟩, True.intro⟩, step142789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39245 : Forces 13 101 9 [1,5,0,0,4,0,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81992
  decide +kernel

theorem step17628 : Forces 13 101 8 [1,5,0,0,4,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step39239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39240⟩, step39241⟩, True.intro⟩, step39242⟩, step39243⟩, True.intro⟩, step39244⟩, step39245⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
