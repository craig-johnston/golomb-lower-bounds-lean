import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21263 : Forces 13 101 8 [4,6,0,0,1,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48546 : Forces 13 101 9 [4,6,7,0,1,0,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step48547 : Forces 13 101 9 [4,6,7,8,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step48548 : Forces 13 101 9 [4,6,7,0,1,8,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x32cb2990730839478c41862082902),(2500,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step99087 : Forces 13 101 10 [4,6,7,0,1,0,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99088 : Forces 13 101 10 [4,6,7,9,1,0,8,0,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99089 : Forces 13 101 10 [4,6,7,0,1,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step99090 : Forces 13 101 10 [4,6,7,0,1,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step252418 : Forces 13 101 12 [4,6,7,0,1,0,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252419 : Forces 13 101 12 [4,6,7,11,1,0,8,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step431917 : Forces 13 101 15 [4,6,7,0,1,11,8,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431918 : Forces 13 101 15 [4,6,7,14,1,11,8,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444447 : Forces 13 101 16 [4,6,7,0,1,11,8,14,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444448 : Forces 13 101 16 [4,6,7,15,1,11,8,14,9,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step444449 : Forces 13 101 16 [4,6,7,0,1,11,8,14,9,15,3,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step431919 : Forces 13 101 15 [4,6,7,0,1,11,8,14,9,0,3,2] [] Required := by
  refine splitGap ?_ step444447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431920 : Forces 13 101 15 [4,6,7,0,1,11,8,0,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step403582 : Forces 13 101 14 [4,6,7,0,1,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step431917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431919⟩, True.intro⟩, step431920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348540 : Forces 13 101 13 [4,6,7,0,1,11,8,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step403582
  decide +kernel

theorem step252420 : Forces 13 101 12 [4,6,7,0,1,11,8,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step348540
  decide +kernel

theorem step348541 : Forces 13 101 13 [4,6,7,0,1,0,8,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348542 : Forces 13 101 13 [4,6,7,12,1,0,8,11,9,0,3,2] [] Required := by
  refine collision 2 5 7 9 20 ?_
  decide +kernel

theorem step348543 : Forces 13 101 13 [4,6,7,0,1,12,8,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step348544 : Forces 13 101 13 [4,6,7,0,1,0,8,11,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step252421 : Forces 13 101 12 [4,6,7,0,1,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step348541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348542⟩, True.intro⟩, step348543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252422 : Forces 13 101 12 [4,6,7,0,1,0,8,0,9,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1325071e398a2c520c2904),(1,p 0x26420e3c73142908),(1,p 0x4210)] ?_
  decide +kernel

theorem step165220 : Forces 13 101 11 [4,6,7,0,1,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step252418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252419⟩, True.intro⟩, step252420⟩, True.intro⟩, step252421⟩, True.intro⟩, step252422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99091 : Forces 13 101 10 [4,6,7,0,1,0,8,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165220
  decide +kernel

theorem step99092 : Forces 13 101 10 [4,6,7,0,1,0,8,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x32990838f1cc5162906),(1666,p 0x9a2420e3463142908),(1667,p 0x4210)] ?_
  decide +kernel

theorem step48549 : Forces 13 101 9 [4,6,7,0,1,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step99087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99088⟩, True.intro⟩, step99089⟩, True.intro⟩, step99090⟩, step99091⟩, step99092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99093 : Forces 13 101 10 [4,6,7,0,1,0,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step99094 : Forces 13 101 10 [4,6,7,9,1,0,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99095 : Forces 13 101 10 [4,6,7,0,1,9,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99096 : Forces 13 101 10 [4,6,7,0,1,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step99097 : Forces 13 101 10 [4,6,7,0,1,0,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step99098 : Forces 13 101 10 [4,6,7,0,1,0,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98941544831468c41852082902),(527,p 0xc94941344831468a41852082902),(1052,p 0x94a489a318a)] ?_
  decide +kernel

theorem step48550 : Forces 13 101 9 [4,6,7,0,1,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step99093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99094⟩, True.intro⟩, step99095⟩, step99096⟩, True.intro⟩, step99097⟩, step99098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99099 : Forces 13 101 10 [4,6,7,0,1,0,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step99100 : Forces 13 101 10 [4,6,7,9,1,0,0,0,8,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99101 : Forces 13 101 10 [4,6,7,0,1,9,0,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252423 : Forces 13 101 12 [4,6,7,0,1,0,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252424 : Forces 13 101 12 [4,6,7,11,1,0,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step431921 : Forces 13 101 15 [4,6,7,0,1,11,9,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431922 : Forces 13 101 15 [4,6,7,14,1,11,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step444450 : Forces 13 101 16 [4,6,7,0,1,11,9,14,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444451 : Forces 13 101 16 [4,6,7,15,1,11,9,14,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step444452 : Forces 13 101 16 [4,6,7,0,1,11,9,14,8,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step431923 : Forces 13 101 15 [4,6,7,0,1,11,9,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step444450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431924 : Forces 13 101 15 [4,6,7,0,1,11,9,0,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step403583 : Forces 13 101 14 [4,6,7,0,1,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step431921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431923⟩, True.intro⟩, step431924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348545 : Forces 13 101 13 [4,6,7,0,1,11,9,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step403583
  decide +kernel

theorem step252425 : Forces 13 101 12 [4,6,7,0,1,11,9,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step348545
  decide +kernel

theorem step348546 : Forces 13 101 13 [4,6,7,0,1,0,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348547 : Forces 13 101 13 [4,6,7,12,1,0,9,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step348548 : Forces 13 101 13 [4,6,7,0,1,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348549 : Forces 13 101 13 [4,6,7,0,1,0,9,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step252426 : Forces 13 101 12 [4,6,7,0,1,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step348546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348547⟩, True.intro⟩, step348548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252427 : Forces 13 101 12 [4,6,7,0,1,0,9,0,8,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1325071e398a2c520c2904),(1,p 0x26420e3c73142908),(1,p 0x4210)] ?_
  decide +kernel

theorem step165221 : Forces 13 101 11 [4,6,7,0,1,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step252423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252424⟩, True.intro⟩, step252425⟩, True.intro⟩, step252426⟩, True.intro⟩, step252427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99102 : Forces 13 101 10 [4,6,7,0,1,0,9,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165221
  decide +kernel

theorem step99103 : Forces 13 101 10 [4,6,7,0,1,0,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step99104 : Forces 13 101 10 [4,6,7,0,1,0,0,0,8,9,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step48551 : Forces 13 101 9 [4,6,7,0,1,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step99099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99100⟩, True.intro⟩, step99101⟩, step99102⟩, step99103⟩, True.intro⟩, step99104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48552 : Forces 13 101 9 [4,6,7,0,1,0,0,0,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step21264 : Forces 13 101 8 [4,6,7,0,1,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48547⟩, True.intro⟩, step48548⟩, step48549⟩, step48550⟩, step48551⟩, step48552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21265 : Forces 13 101 8 [4,6,0,7,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(89,p 0x6596534c8314418834618830c2),(90,p 0x6596534c8314398834518828c2),(714,p 0x6596534c831439882c518828c2),(89,p 0x65955344831439882c518828c2),(89,p 0x6594d144731439882c518828c2),(179,p 0x294a1e318c)] ?_
  decide +kernel

theorem step21266 : Forces 13 101 8 [4,6,0,0,1,7,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(566,p 0x65965324e612728f34618828c2),(566,p 0x6594d120e610728d2c318818c2),(189,p 0x6574d11ce60e728b1c318818c2),(188,p 0x194d11ce70e18c4)] ?_
  decide +kernel

theorem step48553 : Forces 13 101 9 [4,6,0,0,1,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step99105 : Forces 13 101 10 [4,6,8,0,1,0,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99106 : Forces 13 101 10 [4,6,8,9,1,0,7,0,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99107 : Forces 13 101 10 [4,6,8,0,1,9,7,0,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252428 : Forces 13 101 12 [4,6,8,0,1,0,7,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252429 : Forces 13 101 12 [4,6,8,11,1,0,7,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252430 : Forces 13 101 12 [4,6,8,0,1,11,7,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step252431 : Forces 13 101 12 [4,6,8,0,1,0,7,9,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step252432 : Forces 13 101 12 [4,6,8,0,1,0,7,9,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step165222 : Forces 13 101 11 [4,6,8,0,1,0,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step252428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252429⟩, True.intro⟩, step252430⟩, True.intro⟩, True.intro⟩, step252431⟩, step252432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99108 : Forces 13 101 10 [4,6,8,0,1,0,7,9,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165222
  decide +kernel

theorem step252433 : Forces 13 101 12 [4,6,8,0,1,0,7,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252434 : Forces 13 101 12 [4,6,8,11,1,0,7,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252435 : Forces 13 101 12 [4,6,8,0,1,11,7,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step252436 : Forces 13 101 12 [4,6,8,0,1,0,7,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step252437 : Forces 13 101 12 [4,6,8,0,1,0,7,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step165223 : Forces 13 101 11 [4,6,8,0,1,0,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step252433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252434⟩, True.intro⟩, step252435⟩, True.intro⟩, step252436⟩, True.intro⟩, step252437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99109 : Forces 13 101 10 [4,6,8,0,1,0,7,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165223
  decide +kernel

theorem step99110 : Forces 13 101 10 [4,6,8,0,1,0,7,0,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step48554 : Forces 13 101 9 [4,6,8,0,1,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step99105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99106⟩, True.intro⟩, step99107⟩, True.intro⟩, step99108⟩, step99109⟩, step99110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48555 : Forces 13 101 9 [4,6,0,8,1,0,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(811,p 0x32cb2520e448314418834518828c2),(270,p 0x32ca6420e44731439882c518818c2)] ?_
  decide +kernel

theorem step48556 : Forces 13 101 9 [4,6,0,0,1,8,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(64,p 0x32cb2620e31061882933c718838c2),(278,p 0x32cb2620e25061282913c718830c2),(363,p 0xcb2990838f2c318818c2),(1111,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step99111 : Forces 13 101 10 [4,6,0,0,1,0,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99112 : Forces 13 101 10 [4,6,9,0,1,0,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step99113 : Forces 13 101 10 [4,6,0,9,1,0,7,8,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99114 : Forces 13 101 10 [4,6,0,0,1,9,7,8,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99115 : Forces 13 101 10 [4,6,0,0,1,0,7,8,9,0,3,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99116 : Forces 13 101 10 [4,6,0,0,1,0,7,8,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628f2c518828c2),(417,p 0x5494a078e628b1c318818c2),(417,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step48557 : Forces 13 101 9 [4,6,0,0,1,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step99111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99112⟩, step99113⟩, True.intro⟩, step99114⟩, True.intro⟩, True.intro⟩, step99115⟩, step99116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99117 : Forces 13 101 10 [4,6,0,0,1,0,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252438 : Forces 13 101 12 [4,6,9,0,1,0,7,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252439 : Forces 13 101 12 [4,6,9,11,1,0,7,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252440 : Forces 13 101 12 [4,6,9,0,1,11,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step252441 : Forces 13 101 12 [4,6,9,0,1,0,7,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252442 : Forces 13 101 12 [4,6,9,0,1,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step165224 : Forces 13 101 11 [4,6,9,0,1,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step252438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252439⟩, True.intro⟩, step252440⟩, True.intro⟩, step252441⟩, True.intro⟩, step252442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99118 : Forces 13 101 10 [4,6,9,0,1,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165224
  decide +kernel

theorem step99119 : Forces 13 101 10 [4,6,0,9,1,0,7,0,8,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99120 : Forces 13 101 10 [4,6,0,0,1,9,7,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99121 : Forces 13 101 10 [4,6,0,0,1,0,7,9,8,0,3,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99122 : Forces 13 101 10 [4,6,0,0,1,0,7,0,8,9,3,2] [] Required := by
  refine priced 10001 [(625,p 0x64a41c890628f2c518828c2),(313,p 0x4c841c78e628d2c318818c2),(312,p 0x4c841c78e628d1c318818c2),(625,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48558 : Forces 13 101 9 [4,6,0,0,1,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step99117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99118⟩, step99119⟩, True.intro⟩, step99120⟩, True.intro⟩, step99121⟩, True.intro⟩, step99122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48559 : Forces 13 101 9 [4,6,0,0,1,0,7,0,0,8,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1964a41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21267 : Forces 13 101 8 [4,6,0,0,1,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48554⟩, step48555⟩, True.intro⟩, step48556⟩, True.intro⟩, step48557⟩, step48558⟩, step48559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48560 : Forces 13 101 9 [4,6,0,0,1,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step99123 : Forces 13 101 10 [4,6,8,0,1,0,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step99124 : Forces 13 101 10 [4,6,8,9,1,0,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99125 : Forces 13 101 10 [4,6,8,0,1,9,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252443 : Forces 13 101 12 [4,6,8,0,1,0,9,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252444 : Forces 13 101 12 [4,6,8,11,1,0,9,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252445 : Forces 13 101 12 [4,6,8,0,1,11,9,7,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252446 : Forces 13 101 12 [4,6,8,0,1,0,9,7,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step252447 : Forces 13 101 12 [4,6,8,0,1,0,9,7,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step165225 : Forces 13 101 11 [4,6,8,0,1,0,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step252443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252444⟩, True.intro⟩, step252445⟩, True.intro⟩, True.intro⟩, step252446⟩, step252447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99126 : Forces 13 101 10 [4,6,8,0,1,0,9,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165225
  decide +kernel

theorem step99127 : Forces 13 101 10 [4,6,8,0,1,0,0,7,9,0,3,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a4174c931478c41862082902),(1,p 0x19314918a4134c831468a41852082902),(2,p 0x19314918a4134c831468a41852082102),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step99128 : Forces 13 101 10 [4,6,8,0,1,0,0,7,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step48561 : Forces 13 101 9 [4,6,8,0,1,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step99123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99124⟩, True.intro⟩, step99125⟩, step99126⟩, True.intro⟩, step99127⟩, step99128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48562 : Forces 13 101 9 [4,6,0,8,1,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x32c9894134c831439882c518828c2),(286,p 0x32c92941144831439882c518820c2)] ?_
  decide +kernel

theorem step252448 : Forces 13 101 12 [4,6,0,0,1,8,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step252449 : Forces 13 101 12 [4,6,11,0,1,8,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x1964c4a0a92730939478c41862082902),(385,p 0x194c94a088e73073942908)] ?_
  decide +kernel

theorem step252450 : Forces 13 101 12 [4,6,0,11,1,8,0,7,0,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0990730839441c834618830c2),(2500,p 0x5494a439ce)] ?_
  decide +kernel

theorem step252451 : Forces 13 101 12 [4,6,0,0,1,8,11,7,0,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a0624e292612929134618828c2),(362,p 0x1964c4a0524e252612929134618828c2),(120,p 0x1964c4a0524e25261292912c518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252452 : Forces 13 101 12 [4,6,0,0,1,8,0,7,11,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a41724e612728f34618828c2),(435,p 0x19314918a41524e612728f34518828c2),(869,p 0xa52818c6)] ?_
  decide +kernel

theorem step348550 : Forces 13 101 13 [4,6,0,0,1,8,0,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step403584 : Forces 13 101 14 [4,6,12,0,1,8,0,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step403585 : Forces 13 101 14 [4,6,12,13,1,8,0,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step403586 : Forces 13 101 14 [4,6,12,0,1,8,13,7,0,11,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step403587 : Forces 13 101 14 [4,6,12,0,1,8,0,7,13,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x4c839841ca34520c2904)] ?_
  decide +kernel

theorem step348551 : Forces 13 101 13 [4,6,12,0,1,8,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step403584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403585⟩, True.intro⟩, True.intro⟩, step403586⟩, True.intro⟩, step403587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348552 : Forces 13 101 13 [4,6,0,12,1,8,0,7,0,11,3,2] [] Required := by
  refine priced 10002 [(222,p 0x64c4a0a92730939441c834618830c2),(445,p 0x64c4a0a92730939441c834618828c2),(222,p 0x64c4a0990730839441c834618828c2)] ?_
  decide +kernel

theorem step348553 : Forces 13 101 13 [4,6,0,0,1,8,12,7,0,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e252612929134518828c2),(2,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348554 : Forces 13 101 13 [4,6,0,0,1,8,0,7,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c518818c2)] ?_
  decide +kernel

theorem step252453 : Forces 13 101 12 [4,6,0,0,1,8,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step348550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348551⟩, step348552⟩, True.intro⟩, True.intro⟩, step348553⟩, True.intro⟩, step348554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165226 : Forces 13 101 11 [4,6,0,0,1,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step252448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252449⟩, step252450⟩, True.intro⟩, True.intro⟩, step252451⟩, True.intro⟩, step252452⟩, step252453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99129 : Forces 13 101 10 [4,6,0,0,1,8,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165226
  decide +kernel

theorem step48563 : Forces 13 101 9 [4,6,0,0,1,8,0,7,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step99129
  decide +kernel

theorem step99130 : Forces 13 101 10 [4,6,0,0,1,0,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99131 : Forces 13 101 10 [4,6,9,0,1,0,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step99132 : Forces 13 101 10 [4,6,0,9,1,0,8,7,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99133 : Forces 13 101 10 [4,6,0,0,1,9,8,7,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99134 : Forces 13 101 10 [4,6,0,0,1,0,8,7,9,0,3,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99135 : Forces 13 101 10 [4,6,0,0,1,0,8,7,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628f2c518828c2),(417,p 0x5494a078e628b1c318818c2),(417,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step48564 : Forces 13 101 9 [4,6,0,0,1,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step99130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99131⟩, step99132⟩, True.intro⟩, step99133⟩, True.intro⟩, True.intro⟩, step99134⟩, step99135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48565 : Forces 13 101 9 [4,6,0,0,1,0,0,7,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step48566 : Forces 13 101 9 [4,6,0,0,1,0,0,7,0,8,3,2] [] Required := by
  refine priced 11 [(1,p 0x19312826890628d2c518818c2),(2,p 0x12949134631458e18c4)] ?_
  decide +kernel

theorem step21268 : Forces 13 101 8 [4,6,0,0,1,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step48560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48561⟩, step48562⟩, True.intro⟩, step48563⟩, step48564⟩, True.intro⟩, step48565⟩, step48566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48567 : Forces 13 101 9 [4,6,0,0,1,0,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step99136 : Forces 13 101 10 [4,6,8,0,1,0,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step99137 : Forces 13 101 10 [4,6,8,9,1,0,0,0,7,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99138 : Forces 13 101 10 [4,6,8,0,1,9,0,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252454 : Forces 13 101 12 [4,6,8,0,1,0,9,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252455 : Forces 13 101 12 [4,6,8,11,1,0,9,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403588 : Forces 13 101 14 [4,6,8,0,1,11,9,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403589 : Forces 13 101 14 [4,6,8,13,1,11,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step403590 : Forces 13 101 14 [4,6,8,0,1,11,9,13,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step403591 : Forces 13 101 14 [4,6,8,0,1,11,9,0,7,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step348555 : Forces 13 101 13 [4,6,8,0,1,11,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step403588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403590⟩, True.intro⟩, step403591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252456 : Forces 13 101 12 [4,6,8,0,1,11,9,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step348555
  decide +kernel

theorem step252457 : Forces 13 101 12 [4,6,8,0,1,0,9,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step252458 : Forces 13 101 12 [4,6,8,0,1,0,9,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step165227 : Forces 13 101 11 [4,6,8,0,1,0,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step252454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252455⟩, True.intro⟩, step252456⟩, True.intro⟩, step252457⟩, True.intro⟩, step252458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99139 : Forces 13 101 10 [4,6,8,0,1,0,9,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165227
  decide +kernel

theorem step99140 : Forces 13 101 10 [4,6,8,0,1,0,0,9,7,0,3,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a4174c931478c41862082902),(1,p 0x19314918a4134c831468a41852082902),(2,p 0x19314918a4134c831468a41852082102),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step99141 : Forces 13 101 10 [4,6,8,0,1,0,0,0,7,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step48568 : Forces 13 101 9 [4,6,8,0,1,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step99136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99137⟩, True.intro⟩, step99138⟩, step99139⟩, step99140⟩, True.intro⟩, step99141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48569 : Forces 13 101 9 [4,6,0,8,1,0,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x3262926534c831439882c518828c2),(286,p 0x3262924d144831439882c518820c2)] ?_
  decide +kernel

theorem step48570 : Forces 13 101 9 [4,6,0,0,1,8,0,0,7,0,3,2] [] Required := by
  refine priced 9997 [(595,p 0x32629265524e612728f34618830c2),(119,p 0x32629265524e612728f34518828c2),(476,p 0x3262924d11ce60e728b1c318818c2),(239,p 0x739c18c6)] ?_
  decide +kernel

theorem step99142 : Forces 13 101 10 [4,6,0,0,1,0,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252459 : Forces 13 101 12 [4,6,9,0,1,0,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252460 : Forces 13 101 12 [4,6,9,11,1,0,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252461 : Forces 13 101 12 [4,6,9,0,1,11,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step252462 : Forces 13 101 12 [4,6,9,0,1,0,8,11,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step252463 : Forces 13 101 12 [4,6,9,0,1,0,8,0,7,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1325071e398a2c520c2904),(1,p 0x26420e3c73142908),(1,p 0x4210)] ?_
  decide +kernel

theorem step165228 : Forces 13 101 11 [4,6,9,0,1,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step252459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252460⟩, True.intro⟩, step252461⟩, True.intro⟩, step252462⟩, True.intro⟩, step252463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99143 : Forces 13 101 10 [4,6,9,0,1,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step165228
  decide +kernel

theorem step99144 : Forces 13 101 10 [4,6,0,9,1,0,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99145 : Forces 13 101 10 [4,6,0,0,1,9,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99146 : Forces 13 101 10 [4,6,0,0,1,0,8,9,7,0,3,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99147 : Forces 13 101 10 [4,6,0,0,1,0,8,0,7,9,3,2] [] Required := by
  refine priced 10001 [(625,p 0x64a41c890628f2c518828c2),(313,p 0x4c841c78e628d2c318818c2),(312,p 0x4c841c78e628d1c318818c2),(625,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48571 : Forces 13 101 9 [4,6,0,0,1,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step99142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99143⟩, step99144⟩, True.intro⟩, step99145⟩, True.intro⟩, step99146⟩, True.intro⟩, step99147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48572 : Forces 13 101 9 [4,6,0,0,1,0,0,8,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step48573 : Forces 13 101 9 [4,6,0,0,1,0,0,0,7,8,3,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa890628d2c518828c2),(555,p 0x9a278e628d1c318818c2),(1667,p 0x44f34631458e18c4)] ?_
  decide +kernel

theorem step21269 : Forces 13 101 8 [4,6,0,0,1,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step48567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48568⟩, step48569⟩, True.intro⟩, step48570⟩, step48571⟩, step48572⟩, True.intro⟩, step48573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21270 : Forces 13 101 8 [4,6,0,0,1,0,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step9843 : Forces 13 101 7 [4,6,0,0,1,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21264⟩, step21265⟩, True.intro⟩, step21266⟩, step21267⟩, step21268⟩, step21269⟩, step21270⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
