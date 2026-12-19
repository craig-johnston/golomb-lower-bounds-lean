import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11808 : Forces 13 101 8 [1,5,0,0,2,0,0,4,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step26007 : Forces 13 101 9 [1,5,7,0,2,0,0,4,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step26008 : Forces 13 101 9 [1,5,7,8,2,0,0,4,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step26009 : Forces 13 101 9 [1,5,7,0,2,8,0,4,0,0,0,3] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a92730939488e41862083102),(133,p 0x1955325282239cc),(800,p 0x6554c94a039ce),(133,p 0x195494a439ce),(1267,p 0x325294)] ?_
  decide +kernel

theorem step26010 : Forces 13 101 9 [1,5,7,0,2,0,8,4,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step26011 : Forces 13 101 9 [1,5,7,0,2,0,0,4,8,0,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step57105 : Forces 13 101 10 [1,5,7,0,2,0,0,4,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step57106 : Forces 13 101 10 [1,5,7,9,2,0,0,4,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step57107 : Forces 13 101 10 [1,5,7,0,2,9,0,4,0,8,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464c4a0a92730939478c41862083102),(277,p 0x3262d464a4a0990730839468c41852082902),(1389,p 0x18b5894a439ce),(556,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step57108 : Forces 13 101 10 [1,5,7,0,2,0,9,4,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step57109 : Forces 13 101 10 [1,5,7,0,2,0,0,4,9,8,0,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step57110 : Forces 13 101 10 [1,5,7,0,2,0,0,4,0,8,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step26012 : Forces 13 101 9 [1,5,7,0,2,0,0,4,0,8,0,3] [] Required := by
  refine splitGap ?_ step57105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57106⟩, True.intro⟩, step57107⟩, step57108⟩, True.intro⟩, step57109⟩, True.intro⟩, step57110⟩, True.intro⟩
  decide +kernel

theorem step57111 : Forces 13 101 10 [1,5,7,0,2,0,0,4,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step57112 : Forces 13 101 10 [1,5,7,9,2,0,0,4,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57113 : Forces 13 101 10 [1,5,7,0,2,9,0,4,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57114 : Forces 13 101 10 [1,5,7,0,2,0,9,4,0,0,8,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step57115 : Forces 13 101 10 [1,5,7,0,2,0,0,4,9,0,8,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step57116 : Forces 13 101 10 [1,5,7,0,2,0,0,4,0,9,8,3] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step26013 : Forces 13 101 9 [1,5,7,0,2,0,0,4,0,0,8,3] [] Required := by
  refine splitGap ?_ step57111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57112⟩, True.intro⟩, step57113⟩, step57114⟩, True.intro⟩, step57115⟩, step57116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11809 : Forces 13 101 8 [1,5,7,0,2,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step26007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26008⟩, True.intro⟩, step26009⟩, step26010⟩, True.intro⟩, step26011⟩, step26012⟩, step26013⟩, True.intro⟩
  decide +kernel

theorem step11810 : Forces 13 101 8 [1,5,0,7,2,0,0,4,0,0,0,3] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step11811 : Forces 13 101 8 [1,5,0,0,2,7,0,4,0,0,0,3] [] Required := by
  refine priced 9997 [(476,p 0xcb2c98941728e614729134618830c2),(238,p 0xcb2c98941524e612729134618830c2),(1429,p 0x64a52818c6)] ?_
  decide +kernel

theorem step26014 : Forces 13 101 9 [1,5,0,0,2,0,7,4,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step57117 : Forces 13 101 10 [1,5,8,0,2,0,7,4,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step57118 : Forces 13 101 10 [1,5,8,9,2,0,7,4,0,0,0,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57119 : Forces 13 101 10 [1,5,8,0,2,9,7,4,0,0,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57120 : Forces 13 101 10 [1,5,8,0,2,0,7,4,9,0,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step109258 : Forces 13 101 11 [1,5,8,0,2,0,7,4,0,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109259 : Forces 13 101 11 [1,5,8,10,2,0,7,4,0,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step109260 : Forces 13 101 11 [1,5,8,0,2,10,7,4,0,9,0,3] [] Required := by
  refine priced 10001 [(185,p 0x19316a326250312714930a49489041872083902),(93,p 0x19316a326250312714930a49488c41862083102),(185,p 0x19316a3262502d2714930a49488c41862083102),(1389,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step109261 : Forces 13 101 11 [1,5,8,0,2,0,7,4,10,9,0,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step109262 : Forces 13 101 11 [1,5,8,0,2,0,7,4,0,9,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step57121 : Forces 13 101 10 [1,5,8,0,2,0,7,4,0,9,0,3] [] Required := by
  refine splitGap ?_ step109258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109259⟩, True.intro⟩, step109260⟩, True.intro⟩, True.intro⟩, step109261⟩, True.intro⟩, step109262⟩, True.intro⟩
  decide +kernel

theorem step109263 : Forces 13 101 11 [1,5,8,0,2,0,7,4,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step109264 : Forces 13 101 11 [1,5,8,10,2,0,7,4,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109265 : Forces 13 101 11 [1,5,8,0,2,10,7,4,0,0,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109266 : Forces 13 101 11 [1,5,8,0,2,0,7,4,10,0,9,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step433177 : Forces 13 101 16 [1,5,8,0,2,0,7,4,0,10,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433178 : Forces 13 101 16 [1,5,8,15,2,0,7,4,0,10,9,3] [] Required := by
  refine priced 7 [(1,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step433179 : Forces 13 101 16 [1,5,8,0,2,15,7,4,0,10,9,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step433180 : Forces 13 101 16 [1,5,8,0,2,0,7,4,15,10,9,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step406414 : Forces 13 101 15 [1,5,8,0,2,0,7,4,0,10,9,3] [] Required := by
  refine splitGap ?_ step433177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433178⟩, True.intro⟩, step433179⟩, True.intro⟩, True.intro⟩, step433180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354034 : Forces 13 101 14 [1,5,8,0,2,0,7,4,0,10,9,3] [] Required := by
  refine advance 0 3 ?_ step406414
  decide +kernel

theorem step263925 : Forces 13 101 13 [1,5,8,0,2,0,7,4,0,10,9,3] [] Required := by
  refine advance 1 3 ?_ step354034
  decide +kernel

theorem step175994 : Forces 13 101 12 [1,5,8,0,2,0,7,4,0,10,9,3] [] Required := by
  refine advance 10 12 ?_ step263925
  decide +kernel

theorem step109267 : Forces 13 101 11 [1,5,8,0,2,0,7,4,0,10,9,3] [] Required := by
  refine advance 6 8 ?_ step175994
  decide +kernel

theorem step57122 : Forces 13 101 10 [1,5,8,0,2,0,7,4,0,0,9,3] [] Required := by
  refine splitGap ?_ step109263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109264⟩, True.intro⟩, step109265⟩, True.intro⟩, True.intro⟩, step109266⟩, step109267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26015 : Forces 13 101 9 [1,5,8,0,2,0,7,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step57117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57118⟩, True.intro⟩, step57119⟩, True.intro⟩, True.intro⟩, step57120⟩, step57121⟩, step57122⟩, True.intro⟩
  decide +kernel

theorem step26016 : Forces 13 101 9 [1,5,0,8,2,0,7,4,0,0,0,3] [] Required := by
  refine priced 28 [(1,p 0x65964c4a0524e4c8314418834518828c2),(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x65964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step26017 : Forces 13 101 9 [1,5,0,0,2,8,7,4,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step26018 : Forces 13 101 9 [1,5,0,0,2,0,7,4,8,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step57123 : Forces 13 101 10 [1,5,0,0,2,0,7,4,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109268 : Forces 13 101 11 [1,5,9,0,2,0,7,4,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109269 : Forces 13 101 11 [1,5,9,10,2,0,7,4,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step109270 : Forces 13 101 11 [1,5,9,0,2,10,7,4,0,8,0,3] [] Required := by
  refine priced 10001 [(185,p 0x19316a326250312714930a49489041872083902),(93,p 0x19316a326250312714930a49488c41862083102),(185,p 0x19316a3262502d2714930a49488c41862083102),(1389,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step109271 : Forces 13 101 11 [1,5,9,0,2,0,7,4,10,8,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step263926 : Forces 13 101 13 [1,5,9,0,2,0,7,4,0,8,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263927 : Forces 13 101 13 [1,5,9,12,2,0,7,4,0,8,10,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263928 : Forces 13 101 13 [1,5,9,0,2,12,7,4,0,8,10,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step263929 : Forces 13 101 13 [1,5,9,0,2,0,7,4,12,8,10,3] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step175995 : Forces 13 101 12 [1,5,9,0,2,0,7,4,0,8,10,3] [] Required := by
  refine splitGap ?_ step263926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263927⟩, True.intro⟩, step263928⟩, True.intro⟩, True.intro⟩, step263929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109272 : Forces 13 101 11 [1,5,9,0,2,0,7,4,0,8,10,3] [] Required := by
  refine advance 6 8 ?_ step175995
  decide +kernel

theorem step57124 : Forces 13 101 10 [1,5,9,0,2,0,7,4,0,8,0,3] [] Required := by
  refine splitGap ?_ step109268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109269⟩, True.intro⟩, step109270⟩, True.intro⟩, True.intro⟩, step109271⟩, True.intro⟩, step109272⟩, True.intro⟩
  decide +kernel

theorem step57125 : Forces 13 101 10 [1,5,0,9,2,0,7,4,0,8,0,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57126 : Forces 13 101 10 [1,5,0,0,2,9,7,4,0,8,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57127 : Forces 13 101 10 [1,5,0,0,2,0,7,4,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step109273 : Forces 13 101 11 [1,5,0,0,2,0,7,4,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step354035 : Forces 13 101 14 [1,5,10,0,2,0,7,4,0,8,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354036 : Forces 13 101 14 [1,5,10,13,2,0,7,4,0,8,9,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step354037 : Forces 13 101 14 [1,5,10,0,2,13,7,4,0,8,9,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step354038 : Forces 13 101 14 [1,5,10,0,2,0,7,4,13,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263930 : Forces 13 101 13 [1,5,10,0,2,0,7,4,0,8,9,3] [] Required := by
  refine splitGap ?_ step354035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354036⟩, True.intro⟩, step354037⟩, True.intro⟩, True.intro⟩, step354038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175996 : Forces 13 101 12 [1,5,10,0,2,0,7,4,0,8,9,3] [] Required := by
  refine advance 10 12 ?_ step263930
  decide +kernel

theorem step109274 : Forces 13 101 11 [1,5,10,0,2,0,7,4,0,8,9,3] [] Required := by
  refine advance 6 8 ?_ step175996
  decide +kernel

theorem step109275 : Forces 13 101 11 [1,5,0,10,2,0,7,4,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109276 : Forces 13 101 11 [1,5,0,0,2,10,7,4,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109277 : Forces 13 101 11 [1,5,0,0,2,0,7,4,10,8,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57128 : Forces 13 101 10 [1,5,0,0,2,0,7,4,0,8,9,3] [] Required := by
  refine splitGap ?_ step109273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109274⟩, step109275⟩, True.intro⟩, step109276⟩, True.intro⟩, True.intro⟩, step109277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26019 : Forces 13 101 9 [1,5,0,0,2,0,7,4,0,8,0,3] [] Required := by
  refine splitGap ?_ step57123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57124⟩, step57125⟩, True.intro⟩, step57126⟩, True.intro⟩, True.intro⟩, step57127⟩, True.intro⟩, step57128⟩, True.intro⟩
  decide +kernel

theorem step26020 : Forces 13 101 9 [1,5,0,0,2,0,7,4,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step11812 : Forces 13 101 8 [1,5,0,0,2,0,7,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step26014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26015⟩, step26016⟩, True.intro⟩, step26017⟩, True.intro⟩, True.intro⟩, step26018⟩, step26019⟩, step26020⟩, True.intro⟩
  decide +kernel

theorem step11813 : Forces 13 101 8 [1,5,0,0,2,0,0,4,7,0,0,3] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step26021 : Forces 13 101 9 [1,5,0,0,2,0,0,4,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57129 : Forces 13 101 10 [1,5,8,0,2,0,0,4,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step57130 : Forces 13 101 10 [1,5,8,9,2,0,0,4,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step109278 : Forces 13 101 11 [1,5,8,0,2,9,0,4,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step109279 : Forces 13 101 11 [1,5,8,10,2,9,0,4,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step109280 : Forces 13 101 11 [1,5,8,0,2,9,10,4,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step109281 : Forces 13 101 11 [1,5,8,0,2,9,0,4,10,7,0,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step109282 : Forces 13 101 11 [1,5,8,0,2,9,0,4,0,7,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step57131 : Forces 13 101 10 [1,5,8,0,2,9,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step109278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109279⟩, True.intro⟩, True.intro⟩, step109280⟩, True.intro⟩, step109281⟩, True.intro⟩, step109282⟩, True.intro⟩
  decide +kernel

theorem step57132 : Forces 13 101 10 [1,5,8,0,2,0,9,4,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step57133 : Forces 13 101 10 [1,5,8,0,2,0,0,4,9,7,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step109283 : Forces 13 101 11 [1,5,8,0,2,0,0,4,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step109284 : Forces 13 101 11 [1,5,8,10,2,0,0,4,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109285 : Forces 13 101 11 [1,5,8,0,2,10,0,4,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109286 : Forces 13 101 11 [1,5,8,0,2,0,10,4,0,7,9,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step109287 : Forces 13 101 11 [1,5,8,0,2,0,0,4,10,7,9,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step57134 : Forces 13 101 10 [1,5,8,0,2,0,0,4,0,7,9,3] [] Required := by
  refine splitGap ?_ step109283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109284⟩, True.intro⟩, step109285⟩, step109286⟩, True.intro⟩, step109287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26022 : Forces 13 101 9 [1,5,8,0,2,0,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step57129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57130⟩, True.intro⟩, step57131⟩, step57132⟩, True.intro⟩, step57133⟩, True.intro⟩, step57134⟩, True.intro⟩
  decide +kernel

theorem step26023 : Forces 13 101 9 [1,5,0,8,2,0,0,4,0,7,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step57135 : Forces 13 101 10 [1,5,0,0,2,8,0,4,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step57136 : Forces 13 101 10 [1,5,9,0,2,8,0,4,0,7,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d464c4a0a92730939478c41862083102),(666,p 0x3262d45494a088e73073942908),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step57137 : Forces 13 101 10 [1,5,0,9,2,8,0,4,0,7,0,3] [] Required := by
  refine priced 10002 [(250,p 0x3262d464c4a0a94730939441c83c718838c2),(83,p 0x3262d464c4a0992730839441c834618830c2),(500,p 0x3262d464c4a0992730839439c82c518828c2),(84,p 0x3262d464a4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step57138 : Forces 13 101 10 [1,5,0,0,2,8,9,4,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57139 : Forces 13 101 10 [1,5,0,0,2,8,0,4,9,7,0,3] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x19316a16b4911ce60e728d1c318818c2),(256,p 0xc98b50f1ce60e728b1c318818c2),(257,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step175997 : Forces 13 101 12 [1,5,0,0,2,8,0,4,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175998 : Forces 13 101 12 [1,5,11,0,2,8,0,4,0,7,9,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step175999 : Forces 13 101 12 [1,5,0,11,2,8,0,4,0,7,9,3] [] Required := by
  refine priced 9997 [(500,p 0x64c4a0a92730939441c834618830c2),(333,p 0x64c4a0990730839439c834618830c2),(1000,p 0x94a439ce)] ?_
  decide +kernel

theorem step176000 : Forces 13 101 12 [1,5,0,0,2,8,11,4,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176001 : Forces 13 101 12 [1,5,0,0,2,8,0,4,11,7,9,3] [] Required := by
  refine priced 11 [(1,p 0x1524e612728f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step109288 : Forces 13 101 11 [1,5,0,0,2,8,0,4,0,7,9,3] [] Required := by
  refine splitGap ?_ step175997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175998⟩, step175999⟩, True.intro⟩, True.intro⟩, step176000⟩, True.intro⟩, step176001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57140 : Forces 13 101 10 [1,5,0,0,2,8,0,4,0,7,9,3] [] Required := by
  refine advance 4 6 ?_ step109288
  decide +kernel

theorem step26024 : Forces 13 101 9 [1,5,0,0,2,8,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step57135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57136⟩, step57137⟩, True.intro⟩, True.intro⟩, step57138⟩, True.intro⟩, step57139⟩, True.intro⟩, step57140⟩, True.intro⟩
  decide +kernel

theorem step57141 : Forces 13 101 10 [1,5,0,0,2,0,8,4,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109289 : Forces 13 101 11 [1,5,9,0,2,0,8,4,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109290 : Forces 13 101 11 [1,5,9,10,2,0,8,4,0,7,0,3] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step109291 : Forces 13 101 11 [1,5,9,0,2,10,8,4,0,7,0,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step109292 : Forces 13 101 11 [1,5,9,0,2,0,8,4,10,7,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step176002 : Forces 13 101 12 [1,5,9,0,2,0,8,4,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step176003 : Forces 13 101 12 [1,5,9,11,2,0,8,4,0,7,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step176004 : Forces 13 101 12 [1,5,9,0,2,11,8,4,0,7,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step176005 : Forces 13 101 12 [1,5,9,0,2,0,8,4,11,7,10,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step109293 : Forces 13 101 11 [1,5,9,0,2,0,8,4,0,7,10,3] [] Required := by
  refine splitGap ?_ step176002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176003⟩, True.intro⟩, step176004⟩, True.intro⟩, True.intro⟩, step176005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57142 : Forces 13 101 10 [1,5,9,0,2,0,8,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step109289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109290⟩, True.intro⟩, step109291⟩, True.intro⟩, True.intro⟩, step109292⟩, True.intro⟩, step109293⟩, True.intro⟩
  decide +kernel

theorem step57143 : Forces 13 101 10 [1,5,0,9,2,0,8,4,0,7,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step57144 : Forces 13 101 10 [1,5,0,0,2,9,8,4,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57145 : Forces 13 101 10 [1,5,0,0,2,0,8,4,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step57146 : Forces 13 101 10 [1,5,0,0,2,0,8,4,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step26025 : Forces 13 101 9 [1,5,0,0,2,0,8,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step57141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57142⟩, step57143⟩, True.intro⟩, step57144⟩, True.intro⟩, True.intro⟩, step57145⟩, True.intro⟩, step57146⟩, True.intro⟩
  decide +kernel

theorem step26026 : Forces 13 101 9 [1,5,0,0,2,0,0,4,8,7,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step57147 : Forces 13 101 10 [1,5,0,0,2,0,0,4,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57148 : Forces 13 101 10 [1,5,9,0,2,0,0,4,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57149 : Forces 13 101 10 [1,5,0,9,2,0,0,4,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57150 : Forces 13 101 10 [1,5,0,0,2,9,0,4,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step109294 : Forces 13 101 11 [1,5,0,0,2,0,9,4,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109295 : Forces 13 101 11 [1,5,10,0,2,0,9,4,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109296 : Forces 13 101 11 [1,5,0,10,2,0,9,4,0,7,8,3] [] Required := by
  refine priced 9996 [(357,p 0x64c4a0624e4c9314418834518828c2),(714,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step109297 : Forces 13 101 11 [1,5,0,0,2,10,9,4,0,7,8,3] [] Required := by
  refine priced 10005 [(385,p 0x64c4a0624e292614929134618830c2),(769,p 0xa92940d24318818c2),(769,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step109298 : Forces 13 101 11 [1,5,0,0,2,0,9,4,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57151 : Forces 13 101 10 [1,5,0,0,2,0,9,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step109294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109295⟩, step109296⟩, True.intro⟩, step109297⟩, True.intro⟩, True.intro⟩, step109298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57152 : Forces 13 101 10 [1,5,0,0,2,0,0,4,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step26027 : Forces 13 101 9 [1,5,0,0,2,0,0,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step57147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57148⟩, step57149⟩, True.intro⟩, step57150⟩, step57151⟩, True.intro⟩, step57152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11814 : Forces 13 101 8 [1,5,0,0,2,0,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step26021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26022⟩, step26023⟩, True.intro⟩, step26024⟩, step26025⟩, True.intro⟩, step26026⟩, True.intro⟩, step26027⟩, True.intro⟩
  decide +kernel

theorem step26028 : Forces 13 101 9 [1,5,0,0,2,0,0,4,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57153 : Forces 13 101 10 [1,5,8,0,2,0,0,4,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step57154 : Forces 13 101 10 [1,5,8,9,2,0,0,4,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step57155 : Forces 13 101 10 [1,5,8,0,2,9,0,4,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0a92730939478c41862083102),(769,p 0x5494a439ce),(770,p 0xa52839ce),(769,p 0x5294)] ?_
  decide +kernel

theorem step57156 : Forces 13 101 10 [1,5,8,0,2,0,9,4,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step57157 : Forces 13 101 10 [1,5,8,0,2,0,0,4,9,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step57158 : Forces 13 101 10 [1,5,8,0,2,0,0,4,0,9,7,3] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step26029 : Forces 13 101 9 [1,5,8,0,2,0,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step57153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57154⟩, True.intro⟩, step57155⟩, step57156⟩, True.intro⟩, step57157⟩, step57158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26030 : Forces 13 101 9 [1,5,0,8,2,0,0,4,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step26031 : Forces 13 101 9 [1,5,0,0,2,8,0,4,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step57159 : Forces 13 101 10 [1,5,0,0,2,0,8,4,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176006 : Forces 13 101 12 [1,5,9,0,2,0,8,4,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176007 : Forces 13 101 12 [1,5,9,11,2,0,8,4,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step176008 : Forces 13 101 12 [1,5,9,0,2,11,8,4,0,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step176009 : Forces 13 101 12 [1,5,9,0,2,0,8,4,11,0,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step354039 : Forces 13 101 14 [1,5,9,0,2,0,8,4,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354040 : Forces 13 101 14 [1,5,9,13,2,0,8,4,0,11,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step354041 : Forces 13 101 14 [1,5,9,0,2,13,8,4,0,11,7,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354042 : Forces 13 101 14 [1,5,9,0,2,0,8,4,13,11,7,3] [] Required := by
  refine priced 9 [(1,p 0x4c931468a41852082902)] ?_
  decide +kernel

theorem step263931 : Forces 13 101 13 [1,5,9,0,2,0,8,4,0,11,7,3] [] Required := by
  refine splitGap ?_ step354039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354040⟩, True.intro⟩, step354041⟩, True.intro⟩, True.intro⟩, step354042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176010 : Forces 13 101 12 [1,5,9,0,2,0,8,4,0,11,7,3] [] Required := by
  refine advance 6 8 ?_ step263931
  decide +kernel

theorem step109299 : Forces 13 101 11 [1,5,9,0,2,0,8,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step176006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176007⟩, True.intro⟩, step176008⟩, True.intro⟩, True.intro⟩, step176009⟩, step176010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57160 : Forces 13 101 10 [1,5,9,0,2,0,8,4,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109299
  decide +kernel

theorem step57161 : Forces 13 101 10 [1,5,0,9,2,0,8,4,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x1964b4a0524e448314418834518828c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step57162 : Forces 13 101 10 [1,5,0,0,2,9,8,4,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x32a92940d1c318818c2),(714,p 0x32992940b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step57163 : Forces 13 101 10 [1,5,0,0,2,0,8,4,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step176011 : Forces 13 101 12 [1,5,0,0,2,0,8,4,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176012 : Forces 13 101 12 [1,5,11,0,2,0,8,4,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step176013 : Forces 13 101 12 [1,5,0,11,2,0,8,4,0,9,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step176014 : Forces 13 101 12 [1,5,0,0,2,11,8,4,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176015 : Forces 13 101 12 [1,5,0,0,2,0,8,4,11,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step109300 : Forces 13 101 11 [1,5,0,0,2,0,8,4,0,9,7,3] [] Required := by
  refine splitGap ?_ step176011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176012⟩, step176013⟩, True.intro⟩, step176014⟩, True.intro⟩, True.intro⟩, step176015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57164 : Forces 13 101 10 [1,5,0,0,2,0,8,4,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step109300
  decide +kernel

theorem step26032 : Forces 13 101 9 [1,5,0,0,2,0,8,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step57159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57160⟩, step57161⟩, True.intro⟩, step57162⟩, True.intro⟩, True.intro⟩, step57163⟩, step57164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26033 : Forces 13 101 9 [1,5,0,0,2,0,0,4,8,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a992628f2c518828c2),(527,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step57165 : Forces 13 101 10 [1,5,0,0,2,0,0,4,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57166 : Forces 13 101 10 [1,5,9,0,2,0,0,4,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57167 : Forces 13 101 10 [1,5,0,9,2,0,0,4,0,8,7,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831439882c518828c2),(333,p 0x79a318a),(334,p 0x39ce)] ?_
  decide +kernel

theorem step263932 : Forces 13 101 13 [1,5,0,0,2,9,0,4,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263933 : Forces 13 101 13 [1,5,12,0,2,9,0,4,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step263934 : Forces 13 101 13 [1,5,0,12,2,9,0,4,0,8,7,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step354043 : Forces 13 101 14 [1,5,0,0,2,9,12,4,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step354044 : Forces 13 101 14 [1,5,13,0,2,9,12,4,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354045 : Forces 13 101 14 [1,5,0,13,2,9,12,4,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354046 : Forces 13 101 14 [1,5,0,0,2,9,12,4,13,8,7,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step263935 : Forces 13 101 13 [1,5,0,0,2,9,12,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step354043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354044⟩, step354045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354047 : Forces 13 101 14 [1,5,0,0,2,9,0,4,12,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354048 : Forces 13 101 14 [1,5,13,0,2,9,0,4,12,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354049 : Forces 13 101 14 [1,5,0,13,2,9,0,4,12,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354050 : Forces 13 101 14 [1,5,0,0,2,9,13,4,12,8,7,3] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step263936 : Forces 13 101 13 [1,5,0,0,2,9,0,4,12,8,7,3] [] Required := by
  refine splitGap ?_ step354047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354048⟩, step354049⟩, True.intro⟩, True.intro⟩, step354050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176016 : Forces 13 101 12 [1,5,0,0,2,9,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step263932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263933⟩, step263934⟩, True.intro⟩, True.intro⟩, step263935⟩, True.intro⟩, step263936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109301 : Forces 13 101 11 [1,5,0,0,2,9,0,4,0,8,7,3] [] Required := by
  refine advance 4 6 ?_ step176016
  decide +kernel

theorem step57168 : Forces 13 101 10 [1,5,0,0,2,9,0,4,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step109301
  decide +kernel

theorem step176017 : Forces 13 101 12 [1,5,0,0,2,0,9,4,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263937 : Forces 13 101 13 [1,5,11,0,2,0,9,4,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263938 : Forces 13 101 13 [1,5,11,12,2,0,9,4,0,8,7,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step263939 : Forces 13 101 13 [1,5,11,0,2,12,9,4,0,8,7,3] [] Required := by
  refine priced 8 [(1,p 0x5c94a02908),(1,p 0x4c94a02908),(2,p 0x94a42908)] ?_
  decide +kernel

theorem step263940 : Forces 13 101 13 [1,5,11,0,2,0,9,4,12,8,7,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step176018 : Forces 13 101 12 [1,5,11,0,2,0,9,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step263937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263938⟩, True.intro⟩, step263939⟩, True.intro⟩, True.intro⟩, step263940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176019 : Forces 13 101 12 [1,5,0,11,2,0,9,4,0,8,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step176020 : Forces 13 101 12 [1,5,0,0,2,11,9,4,0,8,7,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step176021 : Forces 13 101 12 [1,5,0,0,2,0,9,4,11,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step109302 : Forces 13 101 11 [1,5,0,0,2,0,9,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step176017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176018⟩, step176019⟩, True.intro⟩, step176020⟩, True.intro⟩, True.intro⟩, step176021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57169 : Forces 13 101 10 [1,5,0,0,2,0,9,4,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step109302
  decide +kernel

theorem step57170 : Forces 13 101 10 [1,5,0,0,2,0,0,4,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step26034 : Forces 13 101 9 [1,5,0,0,2,0,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step57165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57166⟩, step57167⟩, True.intro⟩, step57168⟩, step57169⟩, True.intro⟩, step57170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11815 : Forces 13 101 8 [1,5,0,0,2,0,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step26028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26029⟩, step26030⟩, True.intro⟩, step26031⟩, step26032⟩, True.intro⟩, step26033⟩, step26034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4998 : Forces 13 101 7 [1,5,0,0,2,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step11808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11809⟩, step11810⟩, True.intro⟩, step11811⟩, step11812⟩, True.intro⟩, step11813⟩, step11814⟩, step11815⟩, True.intro⟩
  decide +kernel

theorem step1833 : Forces 13 101 6 [1,5,0,0,2,0,0,4,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step4998
  decide +kernel

end Pure13L101
