import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25941 : Forces 13 101 9 [1,5,0,0,2,0,4,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56999 : Forces 13 101 10 [1,5,8,0,2,0,4,7,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step57000 : Forces 13 101 10 [1,5,8,9,2,0,4,7,0,0,0,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57001 : Forces 13 101 10 [1,5,8,0,2,9,4,7,0,0,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57002 : Forces 13 101 10 [1,5,8,0,2,0,4,7,9,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x32c98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step57003 : Forces 13 101 10 [1,5,8,0,2,0,4,7,0,9,0,3] [] Required := by
  refine priced 10004 [(938,p 0x3262d464a4a0524e44831468a41852082902),(312,p 0xc98b515252812939120c5162106),(313,p 0x3262d45494a04a4e4473142908)] ?_
  decide +kernel

theorem step109136 : Forces 13 101 11 [1,5,8,0,2,0,4,7,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step109137 : Forces 13 101 11 [1,5,8,10,2,0,4,7,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109138 : Forces 13 101 11 [1,5,8,0,2,10,4,7,0,0,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109139 : Forces 13 101 11 [1,5,8,0,2,0,4,7,10,0,9,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step433160 : Forces 13 101 16 [1,5,8,0,2,0,4,7,0,10,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433161 : Forces 13 101 16 [1,5,8,15,2,0,4,7,0,10,9,3] [] Required := by
  refine priced 10000 [(10,p 0xc98940c49c99262873103986),(98,p 0xc94940949c89062873103986),(188,p 0x64a4a04a4e4483143188),(532,p 0x325250252722418a),(99,p 0x2e4a50252722418a),(621,p 0x2e4a50252722398a),(99,p 0x17252822398a),(20,p 0x25291e398a),(118,p 0x94a4318c)] ?_
  decide +kernel

theorem step433162 : Forces 13 101 16 [1,5,8,0,2,15,4,7,0,10,9,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step433163 : Forces 13 101 16 [1,5,8,0,2,0,4,7,15,10,9,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step406397 : Forces 13 101 15 [1,5,8,0,2,0,4,7,0,10,9,3] [] Required := by
  refine splitGap ?_ step433160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433161⟩, True.intro⟩, step433162⟩, True.intro⟩, True.intro⟩, step433163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353983 : Forces 13 101 14 [1,5,8,0,2,0,4,7,0,10,9,3] [] Required := by
  refine advance 0 3 ?_ step406397
  decide +kernel

theorem step263838 : Forces 13 101 13 [1,5,8,0,2,0,4,7,0,10,9,3] [] Required := by
  refine advance 1 3 ?_ step353983
  decide +kernel

theorem step175854 : Forces 13 101 12 [1,5,8,0,2,0,4,7,0,10,9,3] [] Required := by
  refine advance 10 12 ?_ step263838
  decide +kernel

theorem step109140 : Forces 13 101 11 [1,5,8,0,2,0,4,7,0,10,9,3] [] Required := by
  refine advance 6 8 ?_ step175854
  decide +kernel

theorem step57004 : Forces 13 101 10 [1,5,8,0,2,0,4,7,0,0,9,3] [] Required := by
  refine splitGap ?_ step109136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109137⟩, True.intro⟩, step109138⟩, True.intro⟩, True.intro⟩, step109139⟩, step109140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25942 : Forces 13 101 9 [1,5,8,0,2,0,4,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step56999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57000⟩, True.intro⟩, step57001⟩, True.intro⟩, True.intro⟩, step57002⟩, step57003⟩, step57004⟩, True.intro⟩
  decide +kernel

theorem step25943 : Forces 13 101 9 [1,5,0,8,2,0,4,7,0,0,0,3] [] Required := by
  refine priced 28 [(1,p 0x65964c4a0524e4c8314418834518828c2),(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x65964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step25944 : Forces 13 101 9 [1,5,0,0,2,8,4,7,0,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x65964c4a0624e312618929344818840c2),(29,p 0x65964c4a0624e312612929344818840c2),(86,p 0x65964c4a0624e312612928f3c718838c2),(891,p 0x19659252812938d24418820c2),(431,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step25945 : Forces 13 101 9 [1,5,0,0,2,0,4,7,8,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step57005 : Forces 13 101 10 [1,5,0,0,2,0,4,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109141 : Forces 13 101 11 [1,5,9,0,2,0,4,7,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109142 : Forces 13 101 11 [1,5,9,10,2,0,4,7,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step109143 : Forces 13 101 11 [1,5,9,0,2,10,4,7,0,8,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step109144 : Forces 13 101 11 [1,5,9,0,2,0,4,7,10,8,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step263839 : Forces 13 101 13 [1,5,9,0,2,0,4,7,0,8,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263840 : Forces 13 101 13 [1,5,9,12,2,0,4,7,0,8,10,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263841 : Forces 13 101 13 [1,5,9,0,2,12,4,7,0,8,10,3] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step263842 : Forces 13 101 13 [1,5,9,0,2,0,4,7,12,8,10,3] [] Required := by
  refine priced 33 [(2,p 0x4c931488c41852082902),(1,p 0x4c931468a41852082902)] ?_
  decide +kernel

theorem step175855 : Forces 13 101 12 [1,5,9,0,2,0,4,7,0,8,10,3] [] Required := by
  refine splitGap ?_ step263839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263840⟩, True.intro⟩, step263841⟩, True.intro⟩, True.intro⟩, step263842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109145 : Forces 13 101 11 [1,5,9,0,2,0,4,7,0,8,10,3] [] Required := by
  refine advance 6 8 ?_ step175855
  decide +kernel

theorem step57006 : Forces 13 101 10 [1,5,9,0,2,0,4,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step109141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109142⟩, True.intro⟩, step109143⟩, True.intro⟩, True.intro⟩, step109144⟩, True.intro⟩, step109145⟩, True.intro⟩
  decide +kernel

theorem step57007 : Forces 13 101 10 [1,5,0,9,2,0,4,7,0,8,0,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57008 : Forces 13 101 10 [1,5,0,0,2,9,4,7,0,8,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57009 : Forces 13 101 10 [1,5,0,0,2,0,4,7,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step109146 : Forces 13 101 11 [1,5,0,0,2,0,4,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step353984 : Forces 13 101 14 [1,5,10,0,2,0,4,7,0,8,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step353985 : Forces 13 101 14 [1,5,10,13,2,0,4,7,0,8,9,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step353986 : Forces 13 101 14 [1,5,10,0,2,13,4,7,0,8,9,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step353987 : Forces 13 101 14 [1,5,10,0,2,0,4,7,13,8,9,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263843 : Forces 13 101 13 [1,5,10,0,2,0,4,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step353984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353985⟩, True.intro⟩, step353986⟩, True.intro⟩, True.intro⟩, step353987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175856 : Forces 13 101 12 [1,5,10,0,2,0,4,7,0,8,9,3] [] Required := by
  refine advance 10 12 ?_ step263843
  decide +kernel

theorem step109147 : Forces 13 101 11 [1,5,10,0,2,0,4,7,0,8,9,3] [] Required := by
  refine advance 6 8 ?_ step175856
  decide +kernel

theorem step109148 : Forces 13 101 11 [1,5,0,10,2,0,4,7,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109149 : Forces 13 101 11 [1,5,0,0,2,10,4,7,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109150 : Forces 13 101 11 [1,5,0,0,2,0,4,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57010 : Forces 13 101 10 [1,5,0,0,2,0,4,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step109146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109147⟩, step109148⟩, True.intro⟩, step109149⟩, True.intro⟩, True.intro⟩, step109150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25946 : Forces 13 101 9 [1,5,0,0,2,0,4,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step57005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57006⟩, step57007⟩, True.intro⟩, step57008⟩, True.intro⟩, True.intro⟩, step57009⟩, True.intro⟩, step57010⟩, True.intro⟩
  decide +kernel

theorem step25947 : Forces 13 101 9 [1,5,0,0,2,0,4,7,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step11759 : Forces 13 101 8 [1,5,0,0,2,0,4,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step25941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25942⟩, step25943⟩, True.intro⟩, step25944⟩, True.intro⟩, True.intro⟩, step25945⟩, step25946⟩, step25947⟩, True.intro⟩
  decide +kernel

theorem step25948 : Forces 13 101 9 [1,5,0,0,2,0,4,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57011 : Forces 13 101 10 [1,5,8,0,2,0,4,0,7,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step57012 : Forces 13 101 10 [1,5,8,9,2,0,4,0,7,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step57013 : Forces 13 101 10 [1,5,8,0,2,9,4,0,7,0,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step57014 : Forces 13 101 10 [1,5,8,0,2,0,4,9,7,0,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step109151 : Forces 13 101 11 [1,5,8,0,2,0,4,0,7,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step109152 : Forces 13 101 11 [1,5,8,10,2,0,4,0,7,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step109153 : Forces 13 101 11 [1,5,8,0,2,10,4,0,7,9,0,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step109154 : Forces 13 101 11 [1,5,8,0,2,0,4,10,7,9,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step109155 : Forces 13 101 11 [1,5,8,0,2,0,4,0,7,9,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step57015 : Forces 13 101 10 [1,5,8,0,2,0,4,0,7,9,0,3] [] Required := by
  refine splitGap ?_ step109151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109152⟩, True.intro⟩, step109153⟩, True.intro⟩, step109154⟩, True.intro⟩, True.intro⟩, step109155⟩, True.intro⟩
  decide +kernel

theorem step109156 : Forces 13 101 11 [1,5,8,0,2,0,4,0,7,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109157 : Forces 13 101 11 [1,5,8,10,2,0,4,0,7,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109158 : Forces 13 101 11 [1,5,8,0,2,10,4,0,7,0,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109159 : Forces 13 101 11 [1,5,8,0,2,0,4,10,7,0,9,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step175857 : Forces 13 101 12 [1,5,8,0,2,0,4,0,7,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step175858 : Forces 13 101 12 [1,5,8,11,2,0,4,0,7,10,9,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step175859 : Forces 13 101 12 [1,5,8,0,2,11,4,0,7,10,9,3] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step175860 : Forces 13 101 12 [1,5,8,0,2,0,4,11,7,10,9,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step109160 : Forces 13 101 11 [1,5,8,0,2,0,4,0,7,10,9,3] [] Required := by
  refine splitGap ?_ step175857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175858⟩, True.intro⟩, step175859⟩, True.intro⟩, step175860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57016 : Forces 13 101 10 [1,5,8,0,2,0,4,0,7,0,9,3] [] Required := by
  refine splitGap ?_ step109156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109157⟩, True.intro⟩, step109158⟩, True.intro⟩, step109159⟩, True.intro⟩, step109160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25949 : Forces 13 101 9 [1,5,8,0,2,0,4,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step57011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57012⟩, True.intro⟩, step57013⟩, True.intro⟩, step57014⟩, True.intro⟩, step57015⟩, step57016⟩, True.intro⟩
  decide +kernel

theorem step25950 : Forces 13 101 9 [1,5,0,8,2,0,4,0,7,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(257,p 0x659314932520e4c831439882c518828c2),(384,p 0x65931492a520e44831439882c518828c2),(257,p 0x65931492a4a0e44831439882c518828c2),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step25951 : Forces 13 101 9 [1,5,0,0,2,8,4,0,7,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step25952 : Forces 13 101 9 [1,5,0,0,2,0,4,8,7,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step57017 : Forces 13 101 10 [1,5,0,0,2,0,4,0,7,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57018 : Forces 13 101 10 [1,5,9,0,2,0,4,0,7,8,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step57019 : Forces 13 101 10 [1,5,0,9,2,0,4,0,7,8,0,3] [] Required := by
  refine priced 49 [(1,p 0x3262d4316932620e54a31441883c618830c2),(4,p 0x3262d431692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57020 : Forces 13 101 10 [1,5,0,0,2,9,4,0,7,8,0,3] [] Required := by
  refine collision 4 7 8 10 15 ?_
  decide +kernel

theorem step57021 : Forces 13 101 10 [1,5,0,0,2,0,4,9,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step109161 : Forces 13 101 11 [1,5,0,0,2,0,4,0,7,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109162 : Forces 13 101 11 [1,5,10,0,2,0,4,0,7,8,9,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109163 : Forces 13 101 11 [1,5,0,10,2,0,4,0,7,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109164 : Forces 13 101 11 [1,5,0,0,2,10,4,0,7,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109165 : Forces 13 101 11 [1,5,0,0,2,0,4,10,7,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57022 : Forces 13 101 10 [1,5,0,0,2,0,4,0,7,8,9,3] [] Required := by
  refine splitGap ?_ step109161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109162⟩, step109163⟩, True.intro⟩, step109164⟩, True.intro⟩, step109165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25953 : Forces 13 101 9 [1,5,0,0,2,0,4,0,7,8,0,3] [] Required := by
  refine splitGap ?_ step57017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57018⟩, step57019⟩, True.intro⟩, step57020⟩, True.intro⟩, step57021⟩, True.intro⟩, True.intro⟩, step57022⟩, True.intro⟩
  decide +kernel

theorem step57023 : Forces 13 101 10 [1,5,0,0,2,0,4,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109166 : Forces 13 101 11 [1,5,9,0,2,0,4,0,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109167 : Forces 13 101 11 [1,5,9,10,2,0,4,0,7,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step109168 : Forces 13 101 11 [1,5,9,0,2,10,4,0,7,0,8,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step109169 : Forces 13 101 11 [1,5,9,0,2,0,4,10,7,0,8,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step109170 : Forces 13 101 11 [1,5,9,0,2,0,4,0,7,10,8,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step57024 : Forces 13 101 10 [1,5,9,0,2,0,4,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step109166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109167⟩, True.intro⟩, step109168⟩, True.intro⟩, step109169⟩, True.intro⟩, step109170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57025 : Forces 13 101 10 [1,5,0,9,2,0,4,0,7,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57026 : Forces 13 101 10 [1,5,0,0,2,9,4,0,7,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57027 : Forces 13 101 10 [1,5,0,0,2,0,4,9,7,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step109171 : Forces 13 101 11 [1,5,0,0,2,0,4,0,7,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109172 : Forces 13 101 11 [1,5,10,0,2,0,4,0,7,9,8,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109173 : Forces 13 101 11 [1,5,0,10,2,0,4,0,7,9,8,3] [] Required := by
  refine priced 10001 [(952,p 0x2e520e44831439882c518828c2),(477,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step109174 : Forces 13 101 11 [1,5,0,0,2,10,4,0,7,9,8,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step109175 : Forces 13 101 11 [1,5,0,0,2,0,4,10,7,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57028 : Forces 13 101 10 [1,5,0,0,2,0,4,0,7,9,8,3] [] Required := by
  refine splitGap ?_ step109171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109172⟩, step109173⟩, True.intro⟩, step109174⟩, True.intro⟩, step109175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25954 : Forces 13 101 9 [1,5,0,0,2,0,4,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step57023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57024⟩, step57025⟩, True.intro⟩, step57026⟩, True.intro⟩, step57027⟩, True.intro⟩, step57028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11760 : Forces 13 101 8 [1,5,0,0,2,0,4,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step25948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25949⟩, step25950⟩, True.intro⟩, step25951⟩, True.intro⟩, step25952⟩, True.intro⟩, step25953⟩, step25954⟩, True.intro⟩
  decide +kernel

theorem step25955 : Forces 13 101 9 [1,5,0,0,2,0,4,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step25956 : Forces 13 101 9 [1,5,8,0,2,0,4,0,0,7,0,3] [] Required := by
  refine priced 11 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step25957 : Forces 13 101 9 [1,5,0,8,2,0,4,0,0,7,0,3] [] Required := by
  refine priced 10001 [(182,p 0x64c5a8cae520e448314398834518828c2),(727,p 0x64c5a8cae520e44831439882c518828c2),(182,p 0x64c5a8caa4a0e44831439882c518828c2),(545,p 0x18b59321081a318a)] ?_
  decide +kernel

theorem step25958 : Forces 13 101 9 [1,5,0,0,2,8,4,0,0,7,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step57029 : Forces 13 101 10 [1,5,0,0,2,0,4,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step57030 : Forces 13 101 10 [1,5,9,0,2,0,4,8,0,7,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c73142908)] ?_
  decide +kernel

theorem step57031 : Forces 13 101 10 [1,5,0,9,2,0,4,8,0,7,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step57032 : Forces 13 101 10 [1,5,0,0,2,9,4,8,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57033 : Forces 13 101 10 [1,5,0,0,2,0,4,8,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step57034 : Forces 13 101 10 [1,5,0,0,2,0,4,8,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step25959 : Forces 13 101 9 [1,5,0,0,2,0,4,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step57029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57030⟩, step57031⟩, True.intro⟩, step57032⟩, True.intro⟩, True.intro⟩, step57033⟩, True.intro⟩, step57034⟩, True.intro⟩
  decide +kernel

theorem step25960 : Forces 13 101 9 [1,5,0,0,2,0,4,0,8,7,0,3] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step57035 : Forces 13 101 10 [1,5,0,0,2,0,4,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57036 : Forces 13 101 10 [1,5,9,0,2,0,4,0,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57037 : Forces 13 101 10 [1,5,0,9,2,0,4,0,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57038 : Forces 13 101 10 [1,5,0,0,2,9,4,0,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step109176 : Forces 13 101 11 [1,5,0,0,2,0,4,9,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109177 : Forces 13 101 11 [1,5,10,0,2,0,4,9,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109178 : Forces 13 101 11 [1,5,0,10,2,0,4,9,0,7,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step109179 : Forces 13 101 11 [1,5,0,0,2,10,4,9,0,7,8,3] [] Required := by
  refine priced 8 [(1,p 0xb92940b1c318818c2),(1,p 0x14948b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step109180 : Forces 13 101 11 [1,5,0,0,2,0,4,9,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57039 : Forces 13 101 10 [1,5,0,0,2,0,4,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step109176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109177⟩, step109178⟩, True.intro⟩, step109179⟩, True.intro⟩, True.intro⟩, step109180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109181 : Forces 13 101 11 [1,5,0,0,2,0,4,0,9,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109182 : Forces 13 101 11 [1,5,10,0,2,0,4,0,9,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109183 : Forces 13 101 11 [1,5,0,10,2,0,4,0,9,7,8,3] [] Required := by
  refine priced 10001 [(952,p 0x2e520e44831439882c518828c2),(477,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step109184 : Forces 13 101 11 [1,5,0,0,2,10,4,0,9,7,8,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step109185 : Forces 13 101 11 [1,5,0,0,2,0,4,10,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57040 : Forces 13 101 10 [1,5,0,0,2,0,4,0,9,7,8,3] [] Required := by
  refine splitGap ?_ step109181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109182⟩, step109183⟩, True.intro⟩, step109184⟩, True.intro⟩, step109185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25961 : Forces 13 101 9 [1,5,0,0,2,0,4,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step57035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57036⟩, step57037⟩, True.intro⟩, step57038⟩, True.intro⟩, step57039⟩, step57040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11761 : Forces 13 101 8 [1,5,0,0,2,0,4,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step25955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25956⟩, step25957⟩, True.intro⟩, step25958⟩, True.intro⟩, step25959⟩, step25960⟩, True.intro⟩, step25961⟩, True.intro⟩
  decide +kernel

end Pure13L101
