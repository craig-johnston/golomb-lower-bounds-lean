import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7916 : Forces 13 101 7 [1,0,0,0,4,0,3,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939320c51e5962882),(1,p 0x1965925281293911cc51a4922082),(1,p 0xcb2992940f18c51638e1882)] ?_
  decide +kernel

theorem step80140 : Forces 13 101 10 [1,6,0,0,4,0,3,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140760 : Forces 13 101 11 [1,6,9,0,4,0,3,5,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step140761 : Forces 13 101 11 [1,6,9,10,4,0,3,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb24a50252722398a),(1,p 0x32caa4a50252722398a)] ?_
  decide +kernel

theorem step140762 : Forces 13 101 11 [1,6,9,0,4,10,3,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb2c92940949c58a41842082102),(1,p 0x32caa4a502527162906)] ?_
  decide +kernel

theorem step140763 : Forces 13 101 11 [1,6,9,0,4,0,3,5,10,0,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step140764 : Forces 13 101 11 [1,6,9,0,4,0,3,5,0,10,0,2] [] Required := by
  refine priced 10001 [(97,p 0x3262d464c4a0624e54931489041882084102),(583,p 0x3262d464c4a0624e4c931488e41852082902),(48,p 0x3262d464a4a0524e44831478a41852082902)] ?_
  decide +kernel

theorem step218432 : Forces 13 101 12 [1,6,9,0,4,0,3,5,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step218433 : Forces 13 101 12 [1,6,9,11,4,0,3,5,0,0,10,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step218434 : Forces 13 101 12 [1,6,9,0,4,11,3,5,0,0,10,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step218435 : Forces 13 101 12 [1,6,9,0,4,0,3,5,11,0,10,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step382811 : Forces 13 101 14 [1,6,9,0,4,0,3,5,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382812 : Forces 13 101 14 [1,6,9,13,4,0,3,5,0,11,10,2] [] Required := by
  refine priced 5001 [(469,p 0x64b4a0524e4483143988),(156,p 0x54a4a04a4e4483143988)] ?_
  decide +kernel

theorem step382813 : Forces 13 101 14 [1,6,9,0,4,13,3,5,0,11,10,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step382814 : Forces 13 101 14 [1,6,9,0,4,0,3,5,13,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step311560 : Forces 13 101 13 [1,6,9,0,4,0,3,5,0,11,10,2] [] Required := by
  refine splitGap ?_ step382811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382812⟩, True.intro⟩, step382813⟩, True.intro⟩, True.intro⟩, step382814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218436 : Forces 13 101 12 [1,6,9,0,4,0,3,5,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step311560
  decide +kernel

theorem step140765 : Forces 13 101 11 [1,6,9,0,4,0,3,5,0,0,10,2] [] Required := by
  refine splitGap ?_ step218432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218433⟩, True.intro⟩, step218434⟩, True.intro⟩, True.intro⟩, step218435⟩, step218436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80141 : Forces 13 101 10 [1,6,9,0,4,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step140760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140761⟩, True.intro⟩, step140762⟩, True.intro⟩, True.intro⟩, step140763⟩, step140764⟩, step140765⟩, True.intro⟩
  decide +kernel

theorem step80142 : Forces 13 101 10 [1,6,0,9,4,0,3,5,0,0,0,2] [] Required := by
  refine priced 10001 [(652,p 0x65964c4a05a4e4c831441882c518828c2),(435,p 0x65954a4a04a4e44831439882c518828c2),(109,p 0x64a52820c6),(543,p 0x2e5294)] ?_
  decide +kernel

theorem step80143 : Forces 13 101 10 [1,6,0,0,4,9,3,5,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step80144 : Forces 13 101 10 [1,6,0,0,4,0,3,5,9,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x659314918a40c51c992629134518828c2),(1667,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step140766 : Forces 13 101 11 [1,6,0,0,4,0,3,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140767 : Forces 13 101 11 [1,6,10,0,4,0,3,5,0,9,0,2] [] Required := by
  refine priced 10001 [(97,p 0x3262d464c4a0624e54931489041882084102),(583,p 0x3262d464c4a0624e4c931488e41852082902),(48,p 0x3262d464a4a0524e44831478a41852082902)] ?_
  decide +kernel

theorem step140768 : Forces 13 101 11 [1,6,0,10,4,0,3,5,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140769 : Forces 13 101 11 [1,6,0,0,4,10,3,5,0,9,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step140770 : Forces 13 101 11 [1,6,0,0,4,0,3,5,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step218437 : Forces 13 101 12 [1,6,0,0,4,0,3,5,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step382815 : Forces 13 101 14 [1,6,11,0,4,0,3,5,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382816 : Forces 13 101 14 [1,6,11,13,4,0,3,5,0,9,10,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step382817 : Forces 13 101 14 [1,6,11,0,4,13,3,5,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step382818 : Forces 13 101 14 [1,6,11,0,4,0,3,5,13,9,10,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311561 : Forces 13 101 13 [1,6,11,0,4,0,3,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step382815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382816⟩, True.intro⟩, step382817⟩, True.intro⟩, True.intro⟩, step382818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218438 : Forces 13 101 12 [1,6,11,0,4,0,3,5,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step311561
  decide +kernel

theorem step218439 : Forces 13 101 12 [1,6,0,11,4,0,3,5,0,9,10,2] [] Required := by
  refine priced 49 [(2,p 0x64c4a0624e4c831441883c518828c2),(1,p 0x64a4a0524e44831441882c518828c2),(1,p 0x64a4a0524e44831439882c518828c2),(1,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step218440 : Forces 13 101 12 [1,6,0,0,4,11,3,5,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step218441 : Forces 13 101 12 [1,6,0,0,4,0,3,5,11,9,10,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step140771 : Forces 13 101 11 [1,6,0,0,4,0,3,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step218437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218438⟩, step218439⟩, True.intro⟩, step218440⟩, True.intro⟩, True.intro⟩, step218441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80145 : Forces 13 101 10 [1,6,0,0,4,0,3,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step140766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140767⟩, step140768⟩, True.intro⟩, step140769⟩, True.intro⟩, True.intro⟩, step140770⟩, True.intro⟩, step140771⟩, True.intro⟩
  decide +kernel

theorem step140772 : Forces 13 101 11 [1,6,0,0,4,0,3,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311562 : Forces 13 101 13 [1,6,10,0,4,0,3,5,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311563 : Forces 13 101 13 [1,6,10,12,4,0,3,5,0,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step311564 : Forces 13 101 13 [1,6,10,0,4,12,3,5,0,0,9,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step311565 : Forces 13 101 13 [1,6,10,0,4,0,3,5,12,0,9,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step382819 : Forces 13 101 14 [1,6,10,0,4,0,3,5,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382820 : Forces 13 101 14 [1,6,10,13,4,0,3,5,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step382821 : Forces 13 101 14 [1,6,10,0,4,13,3,5,0,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step382822 : Forces 13 101 14 [1,6,10,0,4,0,3,5,13,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step311566 : Forces 13 101 13 [1,6,10,0,4,0,3,5,0,12,9,2] [] Required := by
  refine splitGap ?_ step382819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382820⟩, True.intro⟩, step382821⟩, True.intro⟩, True.intro⟩, step382822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218442 : Forces 13 101 12 [1,6,10,0,4,0,3,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step311562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311563⟩, True.intro⟩, step311564⟩, True.intro⟩, True.intro⟩, step311565⟩, step311566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140773 : Forces 13 101 11 [1,6,10,0,4,0,3,5,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218442
  decide +kernel

theorem step140774 : Forces 13 101 11 [1,6,0,10,4,0,3,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a05a4e4c831441883c518828c2),(834,p 0xa52818c6)] ?_
  decide +kernel

theorem step140775 : Forces 13 101 11 [1,6,0,0,4,10,3,5,0,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step140776 : Forces 13 101 11 [1,6,0,0,4,0,3,5,10,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step311567 : Forces 13 101 13 [1,6,0,0,4,0,3,5,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311568 : Forces 13 101 13 [1,6,12,0,4,0,3,5,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step311569 : Forces 13 101 13 [1,6,0,12,4,0,3,5,0,10,9,2] [] Required := by
  refine priced 9997 [(345,p 0x64c4a0624e4c831441883c518828c2),(345,p 0x64a4a0524e44831441882c518828c2),(344,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step311570 : Forces 13 101 13 [1,6,0,0,4,12,3,5,0,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311571 : Forces 13 101 13 [1,6,0,0,4,0,3,5,12,10,9,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step218443 : Forces 13 101 12 [1,6,0,0,4,0,3,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step311567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311568⟩, step311569⟩, True.intro⟩, step311570⟩, True.intro⟩, True.intro⟩, step311571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140777 : Forces 13 101 11 [1,6,0,0,4,0,3,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218443
  decide +kernel

theorem step80146 : Forces 13 101 10 [1,6,0,0,4,0,3,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step140772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140773⟩, step140774⟩, True.intro⟩, step140775⟩, True.intro⟩, True.intro⟩, step140776⟩, step140777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38223 : Forces 13 101 9 [1,6,0,0,4,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step80140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80141⟩, step80142⟩, True.intro⟩, step80143⟩, True.intro⟩, True.intro⟩, step80144⟩, step80145⟩, step80146⟩, True.intro⟩
  decide +kernel

theorem step17150 : Forces 13 101 8 [1,6,0,0,4,0,3,5,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step38223
  decide +kernel

theorem step7917 : Forces 13 101 7 [1,6,0,0,4,0,3,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17150
  decide +kernel

theorem step7918 : Forces 13 101 7 [1,0,6,0,4,0,3,5,0,0,0,2] [] Required := by
  refine priced 10003 [(625,p 0xcb2c98940c49c99262911c83162882),(313,p 0xcb2a92940949c890628b1483122082),(1250,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7919 : Forces 13 101 7 [1,0,0,6,4,0,3,5,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2c96940a49c89062883105962882)] ?_
  decide +kernel

theorem step7920 : Forces 13 101 7 [1,0,0,0,4,6,3,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25261e5962882),(1,p 0x32cb24a5025271a4922082),(1,p 0x1965325281638e1882)] ?_
  decide +kernel

theorem step7921 : Forces 13 101 7 [1,0,0,0,4,0,3,5,6,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7922 : Forces 13 101 7 [1,0,0,0,4,0,3,5,0,6,0,2] [] Required := by
  refine priced 10001 [(106,p 0xc98b519312818939528c52289e3882),(532,p 0xc98b519312818939324c5227962882),(107,p 0xc98b519292814939120c5225962882),(1489,p 0xc5ac38a1082),(319,p 0xa1082)] ?_
  decide +kernel

theorem step7923 : Forces 13 101 7 [1,0,0,0,4,0,3,5,0,0,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3076 : Forces 13 101 6 [1,0,0,0,4,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7917⟩, step7918⟩, step7919⟩, True.intro⟩, step7920⟩, True.intro⟩, True.intro⟩, step7921⟩, step7922⟩, step7923⟩, True.intro⟩
  decide +kernel

theorem step7924 : Forces 13 101 7 [1,0,0,0,4,0,3,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step38224 : Forces 13 101 9 [1,6,0,0,4,0,3,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80147 : Forces 13 101 10 [1,6,8,0,4,0,3,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80148 : Forces 13 101 10 [1,6,8,9,4,0,3,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step80149 : Forces 13 101 10 [1,6,8,0,4,9,3,0,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830941478c41852082902),(834,p 0xcaa529244841c2108),(1666,p 0x325294)] ?_
  decide +kernel

theorem step80150 : Forces 13 101 10 [1,6,8,0,4,0,3,9,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step80151 : Forces 13 101 10 [1,6,8,0,4,0,3,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step140778 : Forces 13 101 11 [1,6,8,0,4,0,3,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step140779 : Forces 13 101 11 [1,6,8,10,4,0,3,0,5,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step140780 : Forces 13 101 11 [1,6,8,0,4,10,3,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step140781 : Forces 13 101 11 [1,6,8,0,4,0,3,10,5,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step140782 : Forces 13 101 11 [1,6,8,0,4,0,3,0,5,10,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step80152 : Forces 13 101 10 [1,6,8,0,4,0,3,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step140778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140779⟩, True.intro⟩, step140780⟩, True.intro⟩, step140781⟩, True.intro⟩, step140782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38225 : Forces 13 101 9 [1,6,8,0,4,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step80147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80148⟩, True.intro⟩, step80149⟩, True.intro⟩, step80150⟩, True.intro⟩, step80151⟩, step80152⟩, True.intro⟩
  decide +kernel

theorem step38226 : Forces 13 101 9 [1,6,0,8,4,0,3,0,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step38227 : Forces 13 101 9 [1,6,0,0,4,8,3,0,5,0,0,2] [] Required := by
  refine priced 40 [(2,p 0x659314932620e29061482913c718838c2),(3,p 0x1964a524890838b1c318818c2),(1,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step38228 : Forces 13 101 9 [1,6,0,0,4,0,3,8,5,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step80153 : Forces 13 101 10 [1,6,0,0,4,0,3,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80154 : Forces 13 101 10 [1,6,9,0,4,0,3,0,5,8,0,2] [] Required := by
  refine priced 10002 [(595,p 0x3262d431692a520e4c831478a41852082902),(119,p 0x3262d431692a520e44731478a41852082902),(953,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step80155 : Forces 13 101 10 [1,6,0,9,4,0,3,0,5,8,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step80156 : Forces 13 101 10 [1,6,0,0,4,9,3,0,5,8,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step80157 : Forces 13 101 10 [1,6,0,0,4,0,3,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140783 : Forces 13 101 11 [1,6,0,0,4,0,3,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140784 : Forces 13 101 11 [1,6,10,0,4,0,3,0,5,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step140785 : Forces 13 101 11 [1,6,0,10,4,0,3,0,5,8,9,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step140786 : Forces 13 101 11 [1,6,0,0,4,10,3,0,5,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step140787 : Forces 13 101 11 [1,6,0,0,4,0,3,10,5,8,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step80158 : Forces 13 101 10 [1,6,0,0,4,0,3,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step140783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140784⟩, step140785⟩, True.intro⟩, step140786⟩, True.intro⟩, step140787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38229 : Forces 13 101 9 [1,6,0,0,4,0,3,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step80153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80154⟩, step80155⟩, True.intro⟩, step80156⟩, True.intro⟩, step80157⟩, True.intro⟩, True.intro⟩, step80158⟩, True.intro⟩
  decide +kernel

theorem step80159 : Forces 13 101 10 [1,6,0,0,4,0,3,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218444 : Forces 13 101 12 [1,6,9,0,4,0,3,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218445 : Forces 13 101 12 [1,6,9,11,4,0,3,0,5,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step218446 : Forces 13 101 12 [1,6,9,0,4,11,3,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step218447 : Forces 13 101 12 [1,6,9,0,4,0,3,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step218448 : Forces 13 101 12 [1,6,9,0,4,0,3,0,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step140788 : Forces 13 101 11 [1,6,9,0,4,0,3,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step218444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218445⟩, True.intro⟩, step218446⟩, True.intro⟩, step218447⟩, True.intro⟩, step218448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80160 : Forces 13 101 10 [1,6,9,0,4,0,3,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140788
  decide +kernel

theorem step218449 : Forces 13 101 12 [1,6,0,9,4,0,3,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218450 : Forces 13 101 12 [1,6,11,9,4,0,3,0,5,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step218451 : Forces 13 101 12 [1,6,0,9,4,11,3,0,5,0,8,2] [] Required := by
  refine priced 5001 [(238,p 0xc98a49931071483094144a083c718838c2),(159,p 0x64c5249928388418420a2c518828c2),(952,p 0x5294)] ?_
  decide +kernel

theorem step218452 : Forces 13 101 12 [1,6,0,9,4,0,3,11,5,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step311572 : Forces 13 101 13 [1,6,0,9,4,0,3,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311573 : Forces 13 101 13 [1,6,12,9,4,0,3,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311574 : Forces 13 101 13 [1,6,0,9,4,12,3,0,5,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311575 : Forces 13 101 13 [1,6,0,9,4,0,3,12,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step218453 : Forces 13 101 12 [1,6,0,9,4,0,3,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step311572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311573⟩, True.intro⟩, True.intro⟩, step311574⟩, True.intro⟩, step311575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140789 : Forces 13 101 11 [1,6,0,9,4,0,3,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step218449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218450⟩, True.intro⟩, True.intro⟩, step218451⟩, True.intro⟩, step218452⟩, True.intro⟩, step218453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80161 : Forces 13 101 10 [1,6,0,9,4,0,3,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140789
  decide +kernel

theorem step218454 : Forces 13 101 12 [1,6,0,0,4,9,3,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step421452 : Forces 13 101 15 [1,6,11,0,4,9,3,0,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421453 : Forces 13 101 15 [1,6,11,14,4,9,3,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421454 : Forces 13 101 15 [1,6,11,0,4,9,3,14,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step439901 : Forces 13 101 16 [1,6,11,0,4,9,3,0,5,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439902 : Forces 13 101 16 [1,6,11,15,4,9,3,0,5,14,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step439903 : Forces 13 101 16 [1,6,11,0,4,9,3,15,5,14,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step421455 : Forces 13 101 15 [1,6,11,0,4,9,3,0,5,14,8,2] [] Required := by
  refine splitGap ?_ step439901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382823 : Forces 13 101 14 [1,6,11,0,4,9,3,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step421452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421454⟩, True.intro⟩, step421455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311576 : Forces 13 101 13 [1,6,11,0,4,9,3,0,5,0,8,2] [] Required := by
  refine advance 4 6 ?_ step382823
  decide +kernel

theorem step218455 : Forces 13 101 12 [1,6,11,0,4,9,3,0,5,0,8,2] [] Required := by
  refine advance 5 7 ?_ step311576
  decide +kernel

theorem step218456 : Forces 13 101 12 [1,6,0,11,4,9,3,0,5,0,8,2] [] Required := by
  refine priced 5001 [(238,p 0xc98a49931071483094144a083c718838c2),(159,p 0x64c5249928388418420a2c518828c2),(952,p 0x5294)] ?_
  decide +kernel

theorem step218457 : Forces 13 101 12 [1,6,0,0,4,9,3,11,5,0,8,2] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step218458 : Forces 13 101 12 [1,6,0,0,4,9,3,0,5,11,8,2] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step140790 : Forces 13 101 11 [1,6,0,0,4,9,3,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step218454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218455⟩, step218456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218457⟩, True.intro⟩, step218458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80162 : Forces 13 101 10 [1,6,0,0,4,9,3,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140790
  decide +kernel

theorem step80163 : Forces 13 101 10 [1,6,0,0,4,0,3,9,5,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step218459 : Forces 13 101 12 [1,6,0,0,4,0,3,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218460 : Forces 13 101 12 [1,6,11,0,4,0,3,0,5,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311577 : Forces 13 101 13 [1,6,0,11,4,0,3,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311578 : Forces 13 101 13 [1,6,12,11,4,0,3,0,5,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step311579 : Forces 13 101 13 [1,6,0,11,4,12,3,0,5,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311580 : Forces 13 101 13 [1,6,0,11,4,0,3,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step218461 : Forces 13 101 12 [1,6,0,11,4,0,3,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step311577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311578⟩, True.intro⟩, True.intro⟩, step311579⟩, True.intro⟩, step311580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218462 : Forces 13 101 12 [1,6,0,0,4,11,3,0,5,9,8,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step218463 : Forces 13 101 12 [1,6,0,0,4,0,3,11,5,9,8,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step140791 : Forces 13 101 11 [1,6,0,0,4,0,3,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step218459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218460⟩, step218461⟩, True.intro⟩, step218462⟩, True.intro⟩, step218463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80164 : Forces 13 101 10 [1,6,0,0,4,0,3,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140791
  decide +kernel

theorem step38230 : Forces 13 101 9 [1,6,0,0,4,0,3,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step80159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80160⟩, step80161⟩, True.intro⟩, step80162⟩, True.intro⟩, step80163⟩, True.intro⟩, step80164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17151 : Forces 13 101 8 [1,6,0,0,4,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step38224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38225⟩, step38226⟩, True.intro⟩, step38227⟩, True.intro⟩, step38228⟩, True.intro⟩, step38229⟩, step38230⟩, True.intro⟩
  decide +kernel

theorem step7925 : Forces 13 101 7 [1,6,0,0,4,0,3,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17151
  decide +kernel

theorem step17152 : Forces 13 101 8 [1,0,6,0,4,0,3,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step80165 : Forces 13 101 10 [1,7,6,0,4,0,3,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80166 : Forces 13 101 10 [1,7,6,9,4,0,3,0,5,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step80167 : Forces 13 101 10 [1,7,6,0,4,9,3,0,5,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step80168 : Forces 13 101 10 [1,7,6,0,4,0,3,9,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step80169 : Forces 13 101 10 [1,7,6,0,4,0,3,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step140792 : Forces 13 101 11 [1,7,6,0,4,0,3,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step140793 : Forces 13 101 11 [1,7,6,10,4,0,3,0,5,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140794 : Forces 13 101 11 [1,7,6,0,4,10,3,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140795 : Forces 13 101 11 [1,7,6,0,4,0,3,10,5,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step140796 : Forces 13 101 11 [1,7,6,0,4,0,3,0,5,10,9,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step80170 : Forces 13 101 10 [1,7,6,0,4,0,3,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step140792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140793⟩, True.intro⟩, step140794⟩, True.intro⟩, step140795⟩, True.intro⟩, step140796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38231 : Forces 13 101 9 [1,7,6,0,4,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step80165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80166⟩, True.intro⟩, step80167⟩, True.intro⟩, step80168⟩, True.intro⟩, step80169⟩, step80170⟩, True.intro⟩
  decide +kernel

theorem step17153 : Forces 13 101 8 [1,7,6,0,4,0,3,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step38231
  decide +kernel

theorem step17154 : Forces 13 101 8 [1,0,6,7,4,0,3,0,5,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step17155 : Forces 13 101 8 [1,0,6,0,4,7,3,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17156 : Forces 13 101 8 [1,0,6,0,4,0,3,7,5,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17157 : Forces 13 101 8 [1,0,6,0,4,0,3,0,5,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38232 : Forces 13 101 9 [1,0,6,0,4,0,3,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step38233 : Forces 13 101 9 [1,8,6,0,4,0,3,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38234 : Forces 13 101 9 [1,0,6,8,4,0,3,0,5,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x19314932620e4c931441881cc3162882),(143,p 0x19314932620e4c8314398818c3162882),(71,p 0xc98a495290722398a1cc4162882),(572,p 0xc98a49325071e398a1cc4122082)] ?_
  decide +kernel

theorem step38235 : Forces 13 101 9 [1,0,6,0,4,8,3,0,5,0,7,2] [] Required := by
  refine priced 10000 [(83,p 0x19314932620e29061482911c831e3882),(334,p 0x1931492a520e250612828f1c83162882),(916,p 0xc98a493250710830d14830e1882),(667,p 0x529421080e1882)] ?_
  decide +kernel

theorem step38236 : Forces 13 101 9 [1,0,6,0,4,0,3,8,5,0,7,2] [] Required := by
  refine priced 10000 [(625,p 0x19314918a40c51c992628f1883162882),(125,p 0x19314918a40c51c990628d1483162882),(708,p 0x294a10630910830e1882),(292,p 0x14a50910830e1882)] ?_
  decide +kernel

theorem step38237 : Forces 13 101 9 [1,0,6,0,4,0,3,0,5,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step17158 : Forces 13 101 8 [1,0,6,0,4,0,3,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step38232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38233⟩, True.intro⟩, step38234⟩, True.intro⟩, step38235⟩, True.intro⟩, step38236⟩, True.intro⟩, step38237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7926 : Forces 13 101 7 [1,0,6,0,4,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step17152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17153⟩, True.intro⟩, step17154⟩, True.intro⟩, step17155⟩, True.intro⟩, step17156⟩, True.intro⟩, step17157⟩, step17158⟩, True.intro⟩
  decide +kernel

theorem step7927 : Forces 13 101 7 [1,0,0,6,4,0,3,0,5,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7928 : Forces 13 101 7 [1,0,0,0,4,6,3,0,5,0,0,2] [] Required := by
  refine priced 10001 [(216,p 0xcb2629264c41c620c31052679e3882),(431,p 0xcb2629254941c4a0c25051e6962882),(456,p 0x32c98a49321071a38e1882),(360,p 0x64a52838e1882)] ?_
  decide +kernel

theorem step7929 : Forces 13 101 7 [1,0,0,0,4,0,3,6,5,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7930 : Forces 13 101 7 [1,0,0,0,4,0,3,0,5,6,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step17159 : Forces 13 101 8 [1,0,0,0,4,0,3,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step17160 : Forces 13 101 8 [1,7,0,0,4,0,3,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step80171 : Forces 13 101 10 [1,0,7,0,4,0,3,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218464 : Forces 13 101 12 [1,9,7,0,4,0,3,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218465 : Forces 13 101 12 [1,9,7,11,4,0,3,0,5,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step311581 : Forces 13 101 13 [1,9,7,0,4,11,3,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311582 : Forces 13 101 13 [1,9,7,12,4,11,3,0,5,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step311583 : Forces 13 101 13 [1,9,7,0,4,11,3,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step311584 : Forces 13 101 13 [1,9,7,0,4,11,3,0,5,12,6,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step218466 : Forces 13 101 12 [1,9,7,0,4,11,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step311581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311583⟩, True.intro⟩, step311584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218467 : Forces 13 101 12 [1,9,7,0,4,0,3,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step218468 : Forces 13 101 12 [1,9,7,0,4,0,3,0,5,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step140797 : Forces 13 101 11 [1,9,7,0,4,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step218464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218465⟩, True.intro⟩, step218466⟩, True.intro⟩, step218467⟩, True.intro⟩, step218468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80172 : Forces 13 101 10 [1,9,7,0,4,0,3,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step140797
  decide +kernel

theorem step80173 : Forces 13 101 10 [1,0,7,9,4,0,3,0,5,0,6,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140798 : Forces 13 101 11 [1,0,7,0,4,9,3,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step421456 : Forces 13 101 15 [1,10,7,0,4,9,3,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421457 : Forces 13 101 15 [1,10,7,14,4,9,3,0,5,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421458 : Forces 13 101 15 [1,10,7,0,4,9,3,14,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step421459 : Forces 13 101 15 [1,10,7,0,4,9,3,0,5,14,6,2] [] Required := by
  refine priced 4 [(1,p 0x132507162906)] ?_
  decide +kernel

theorem step382824 : Forces 13 101 14 [1,10,7,0,4,9,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step421456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421458⟩, True.intro⟩, step421459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311585 : Forces 13 101 13 [1,10,7,0,4,9,3,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step382824
  decide +kernel

theorem step218469 : Forces 13 101 12 [1,10,7,0,4,9,3,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311585
  decide +kernel

theorem step140799 : Forces 13 101 11 [1,10,7,0,4,9,3,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step218469
  decide +kernel

theorem step140800 : Forces 13 101 11 [1,0,7,10,4,9,3,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140801 : Forces 13 101 11 [1,0,7,0,4,9,3,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step140802 : Forces 13 101 11 [1,0,7,0,4,9,3,0,5,10,6,2] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step80174 : Forces 13 101 10 [1,0,7,0,4,9,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step140798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140799⟩, True.intro⟩, step140800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140801⟩, True.intro⟩, step140802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80175 : Forces 13 101 10 [1,0,7,0,4,0,3,9,5,0,6,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step80176 : Forces 13 101 10 [1,0,7,0,4,0,3,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38238 : Forces 13 101 9 [1,0,7,0,4,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80172⟩, True.intro⟩, step80173⟩, True.intro⟩, step80174⟩, True.intro⟩, step80175⟩, True.intro⟩, step80176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17161 : Forces 13 101 8 [1,0,7,0,4,0,3,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38238
  decide +kernel

theorem step17162 : Forces 13 101 8 [1,0,0,7,4,0,3,0,5,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x32629264c41c99262873107962882),(555,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step17163 : Forces 13 101 8 [1,0,0,0,4,7,3,0,5,0,6,2] [] Required := by
  refine priced 10000 [(147,p 0x32629264c41c520c25052279e3882),(1029,p 0x3262924c941c420c21051e58e1882),(148,p 0x18a51321071638e1882),(441,p 0x18a51121071638e1882),(147,p 0x529421081238a1082),(735,p 0x38a1082)] ?_
  decide +kernel

theorem step17164 : Forces 13 101 8 [1,0,0,0,4,0,3,7,5,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step17165 : Forces 13 101 8 [1,0,0,0,4,0,3,0,5,7,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step7931 : Forces 13 101 7 [1,0,0,0,4,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step17159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17160⟩, step17161⟩, step17162⟩, True.intro⟩, step17163⟩, True.intro⟩, step17164⟩, True.intro⟩, step17165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3077 : Forces 13 101 6 [1,0,0,0,4,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7925⟩, step7926⟩, step7927⟩, True.intro⟩, step7928⟩, True.intro⟩, step7929⟩, True.intro⟩, step7930⟩, step7931⟩, True.intro⟩
  decide +kernel

end Pure13L101
