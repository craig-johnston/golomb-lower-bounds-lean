import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21092 : Forces 13 101 8 [2,4,0,0,1,0,5,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48242 : Forces 13 101 9 [2,4,7,0,1,0,5,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step48243 : Forces 13 101 9 [2,4,7,8,1,0,5,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step48244 : Forces 13 101 9 [2,4,7,0,1,8,5,0,0,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step48245 : Forces 13 101 9 [2,4,7,0,1,0,5,8,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step48246 : Forces 13 101 9 [2,4,7,0,1,0,5,0,8,0,0,3] [] Required := by
  refine priced 33 [(1,p 0x65931492e520e4c931478c41852082902),(2,p 0x65931492a520e44831468a41852082902),(2,p 0x659294926420e3c73142908)] ?_
  decide +kernel

theorem step48247 : Forces 13 101 9 [2,4,7,0,1,0,5,0,0,8,0,3] [] Required := by
  refine priced 10003 [(1053,p 0x64c5a8caa520e44831468a41852082902),(526,p 0x64c5a8aa2420e3c73142108),(526,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step48248 : Forces 13 101 9 [2,4,7,0,1,0,5,0,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step21093 : Forces 13 101 8 [2,4,7,0,1,0,5,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step48242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48243⟩, True.intro⟩, step48244⟩, True.intro⟩, step48245⟩, step48246⟩, step48247⟩, step48248⟩, True.intro⟩
  decide +kernel

theorem step21094 : Forces 13 101 8 [2,4,0,7,1,0,5,0,0,0,0,3] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step21095 : Forces 13 101 8 [2,4,0,0,1,7,5,0,0,0,0,3] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step48249 : Forces 13 101 9 [2,4,0,0,1,0,5,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step48250 : Forces 13 101 9 [2,4,8,0,1,0,5,7,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step48251 : Forces 13 101 9 [2,4,0,8,1,0,5,7,0,0,0,3] [] Required := by
  refine priced 28 [(1,p 0x65964c4a0524e4c8314418834518828c2),(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x65964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48252 : Forces 13 101 9 [2,4,0,0,1,8,5,7,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32cb26250252712930f2c518828c2),(1,p 0x19659252812938d24418820c2),(1,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step48253 : Forces 13 101 9 [2,4,0,0,1,0,5,7,8,0,0,3] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48254 : Forces 13 101 9 [2,4,0,0,1,0,5,7,0,8,0,3] [] Required := by
  refine priced 10000 [(247,p 0x64c5a8c98940a49c990628f2c518828c2),(123,p 0x64c5a8c96940a49c890628f2c518828c2),(371,p 0x64c5a8c94940a49c890628f2c518828c2),(123,p 0x64c5a8c94940a49c890628d2c518828c2),(741,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step98618 : Forces 13 101 10 [2,4,0,0,1,0,5,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164634 : Forces 13 101 11 [2,4,9,0,1,0,5,7,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step164635 : Forces 13 101 11 [2,4,9,10,1,0,5,7,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step164636 : Forces 13 101 11 [2,4,9,0,1,10,5,7,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step164637 : Forces 13 101 11 [2,4,9,0,1,0,5,7,10,0,8,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478c41862082902)] ?_
  decide +kernel

theorem step164638 : Forces 13 101 11 [2,4,9,0,1,0,5,7,0,10,8,3] [] Required := by
  refine priced 10000 [(909,p 0x64a4a0524e44831468a41852082902),(455,p 0x5494a04a4e3c73142908),(454,p 0x264a503c73142908)] ?_
  decide +kernel

theorem step98619 : Forces 13 101 10 [2,4,9,0,1,0,5,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step164634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164635⟩, True.intro⟩, step164636⟩, True.intro⟩, True.intro⟩, step164637⟩, step164638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98620 : Forces 13 101 10 [2,4,0,9,1,0,5,7,0,0,8,3] [] Required := by
  refine priced 9997 [(357,p 0x1964c4a0524e4c8314418834518828c2),(714,p 0x1964a4a04a4e44731439882c518828c2),(1072,p 0x5494a4318c),(357,p 0x5294)] ?_
  decide +kernel

theorem step98621 : Forces 13 101 10 [2,4,0,0,1,9,5,7,0,0,8,3] [] Required := by
  refine priced 10000 [(385,p 0x1964c4a05a4e252612929134618830c2),(384,p 0x1964c4a0524e252612928f34518828c2),(193,p 0x32992940b1c318818c2),(961,p 0xa52818c6),(385,p 0x5294)] ?_
  decide +kernel

theorem step98622 : Forces 13 101 10 [2,4,0,0,1,0,5,7,9,0,8,3] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step98623 : Forces 13 101 10 [2,4,0,0,1,0,5,7,0,9,8,3] [] Required := by
  refine priced 10000 [(833,p 0xc96940a49c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step48255 : Forces 13 101 9 [2,4,0,0,1,0,5,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step98618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98619⟩, step98620⟩, True.intro⟩, step98621⟩, True.intro⟩, True.intro⟩, step98622⟩, step98623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21096 : Forces 13 101 8 [2,4,0,0,1,0,5,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step48249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48250⟩, step48251⟩, True.intro⟩, step48252⟩, True.intro⟩, True.intro⟩, step48253⟩, step48254⟩, step48255⟩, True.intro⟩
  decide +kernel

theorem step48256 : Forces 13 101 9 [2,4,0,0,1,0,5,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48257 : Forces 13 101 9 [2,4,8,0,1,0,5,0,7,0,0,3] [] Required := by
  refine priced 33 [(1,p 0x65931492e520e4c931478c41852082902),(2,p 0x65931492a520e44831468a41852082902),(2,p 0x659294926420e3c73142908)] ?_
  decide +kernel

theorem step48258 : Forces 13 101 9 [2,4,0,8,1,0,5,0,7,0,0,3] [] Required := by
  refine priced 10003 [(118,p 0x659314932520e4c931441883c718838c2),(79,p 0x6593149324a0e4c8314398834518828c2),(630,p 0x6593149324a0e4c831439882c518828c2),(118,p 0x65931492e4a0e4c831439882c518828c2),(79,p 0x6593149264a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step48259 : Forces 13 101 9 [2,4,0,0,1,8,5,0,7,0,0,3] [] Required := by
  refine priced 10000 [(750,p 0x659314932520e250612828f34618828c2),(83,p 0x1964c524992838b1c318818c2),(334,p 0x6592d4912840b1c318818c2),(166,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step48260 : Forces 13 101 9 [2,4,0,0,1,0,5,8,7,0,0,3] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48261 : Forces 13 101 9 [2,4,0,0,1,0,5,0,7,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98624 : Forces 13 101 10 [2,4,0,0,1,0,5,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164639 : Forces 13 101 11 [2,4,9,0,1,0,5,0,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step164640 : Forces 13 101 11 [2,4,9,10,1,0,5,0,7,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step164641 : Forces 13 101 11 [2,4,9,0,1,10,5,0,7,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step164642 : Forces 13 101 11 [2,4,9,0,1,0,5,10,7,0,8,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step164643 : Forces 13 101 11 [2,4,9,0,1,0,5,0,7,10,8,3] [] Required := by
  refine priced 10002 [(667,p 0x2e520e44831468a41852082902),(666,p 0x990838f1cc5162906),(667,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step98625 : Forces 13 101 10 [2,4,9,0,1,0,5,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step164639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164640⟩, True.intro⟩, step164641⟩, True.intro⟩, step164642⟩, True.intro⟩, step164643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98626 : Forces 13 101 10 [2,4,0,9,1,0,5,0,7,0,8,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932520e4c8314418834518828c2),(714,p 0x1931492a4a0e44731439882c518828c2),(1072,p 0x14a508420318c),(357,p 0xa5284210)] ?_
  decide +kernel

theorem step98627 : Forces 13 101 10 [2,4,0,0,1,9,5,0,7,0,8,3] [] Required := by
  refine priced 10000 [(323,p 0x19314932520e250612828f34618828c2),(322,p 0x193149324a0e250610828f34618828c2),(323,p 0x64a524990838d1c318818c2),(645,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step98628 : Forces 13 101 10 [2,4,0,0,1,0,5,9,7,0,8,3] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step98629 : Forces 13 101 10 [2,4,0,0,1,0,5,0,7,9,8,3] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48262 : Forces 13 101 9 [2,4,0,0,1,0,5,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step98624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98625⟩, step98626⟩, True.intro⟩, step98627⟩, True.intro⟩, step98628⟩, True.intro⟩, step98629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21097 : Forces 13 101 8 [2,4,0,0,1,0,5,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step48256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48257⟩, step48258⟩, True.intro⟩, step48259⟩, True.intro⟩, step48260⟩, True.intro⟩, step48261⟩, step48262⟩, True.intro⟩
  decide +kernel

theorem step21098 : Forces 13 101 8 [2,4,0,0,1,0,5,0,0,7,0,3] [] Required := by
  refine priced 10000 [(833,p 0xc98b5195ca41c890628f2c518828c2),(834,p 0xc98b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48263 : Forces 13 101 9 [2,4,0,0,1,0,5,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98630 : Forces 13 101 10 [2,4,8,0,1,0,5,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98631 : Forces 13 101 10 [2,4,8,9,1,0,5,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98632 : Forces 13 101 10 [2,4,8,0,1,9,5,0,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98633 : Forces 13 101 10 [2,4,8,0,1,0,5,9,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step251816 : Forces 13 101 12 [2,4,8,0,1,0,5,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251817 : Forces 13 101 12 [2,4,8,11,1,0,5,0,9,0,7,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step251818 : Forces 13 101 12 [2,4,8,0,1,11,5,0,9,0,7,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403303 : Forces 13 101 14 [2,4,8,0,1,0,5,11,9,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403304 : Forces 13 101 14 [2,4,8,13,1,0,5,11,9,0,7,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step403305 : Forces 13 101 14 [2,4,8,0,1,13,5,11,9,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step403306 : Forces 13 101 14 [2,4,8,0,1,0,5,11,9,13,7,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step348135 : Forces 13 101 13 [2,4,8,0,1,0,5,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step403303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403304⟩, True.intro⟩, step403305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251819 : Forces 13 101 12 [2,4,8,0,1,0,5,11,9,0,7,3] [] Required := by
  refine advance 1 3 ?_ step348135
  decide +kernel

theorem step403307 : Forces 13 101 14 [2,4,8,0,1,0,5,0,9,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step403308 : Forces 13 101 14 [2,4,8,13,1,0,5,0,9,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step403309 : Forces 13 101 14 [2,4,8,0,1,13,5,0,9,11,7,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step403310 : Forces 13 101 14 [2,4,8,0,1,0,5,13,9,11,7,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step348136 : Forces 13 101 13 [2,4,8,0,1,0,5,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step403307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403308⟩, True.intro⟩, step403309⟩, True.intro⟩, step403310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251820 : Forces 13 101 12 [2,4,8,0,1,0,5,0,9,11,7,3] [] Required := by
  refine advance 1 3 ?_ step348136
  decide +kernel

theorem step164644 : Forces 13 101 11 [2,4,8,0,1,0,5,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step251816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251817⟩, True.intro⟩, step251818⟩, True.intro⟩, step251819⟩, True.intro⟩, step251820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98634 : Forces 13 101 10 [2,4,8,0,1,0,5,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step164644
  decide +kernel

theorem step98635 : Forces 13 101 10 [2,4,8,0,1,0,5,0,0,9,7,3] [] Required := by
  refine priced 11 [(1,p 0xcaa520e44831468a41852082902),(1,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step48264 : Forces 13 101 9 [2,4,8,0,1,0,5,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step98630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98631⟩, True.intro⟩, step98632⟩, True.intro⟩, step98633⟩, step98634⟩, step98635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48265 : Forces 13 101 9 [2,4,0,8,1,0,5,0,0,0,7,3] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step48266 : Forces 13 101 9 [2,4,0,0,1,8,5,0,0,0,7,3] [] Required := by
  refine priced 10001 [(43,p 0x32cb2620e31061882933c718838c2),(427,p 0x32cb2620e29061282913c718838c2),(256,p 0xcaa990838b1c318818c2),(471,p 0xcaa890838b1c318818c2),(256,p 0xca6890838b1c318818c2),(726,p 0x4a52)] ?_
  decide +kernel

theorem step98636 : Forces 13 101 10 [2,4,0,0,1,0,5,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step98637 : Forces 13 101 10 [2,4,9,0,1,0,5,8,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step98638 : Forces 13 101 10 [2,4,0,9,1,0,5,8,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98639 : Forces 13 101 10 [2,4,0,0,1,9,5,8,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98640 : Forces 13 101 10 [2,4,0,0,1,0,5,8,9,0,7,3] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step251821 : Forces 13 101 12 [2,4,0,0,1,0,5,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step348137 : Forces 13 101 13 [2,4,11,0,1,0,5,8,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348138 : Forces 13 101 13 [2,4,11,12,1,0,5,8,0,9,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step348139 : Forces 13 101 13 [2,4,11,0,1,12,5,8,0,9,7,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step348140 : Forces 13 101 13 [2,4,11,0,1,0,5,8,12,9,7,3] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step251822 : Forces 13 101 12 [2,4,11,0,1,0,5,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step348137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348138⟩, True.intro⟩, step348139⟩, True.intro⟩, True.intro⟩, step348140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251823 : Forces 13 101 12 [2,4,0,11,1,0,5,8,0,9,7,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step251824 : Forces 13 101 12 [2,4,0,0,1,11,5,8,0,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251825 : Forces 13 101 12 [2,4,0,0,1,0,5,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164645 : Forces 13 101 11 [2,4,0,0,1,0,5,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step251821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251822⟩, step251823⟩, True.intro⟩, step251824⟩, True.intro⟩, True.intro⟩, step251825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98641 : Forces 13 101 10 [2,4,0,0,1,0,5,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step164645
  decide +kernel

theorem step48267 : Forces 13 101 9 [2,4,0,0,1,0,5,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step98636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98637⟩, step98638⟩, True.intro⟩, step98639⟩, True.intro⟩, True.intro⟩, step98640⟩, step98641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98642 : Forces 13 101 10 [2,4,0,0,1,0,5,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251826 : Forces 13 101 12 [2,4,9,0,1,0,5,0,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251827 : Forces 13 101 12 [2,4,9,11,1,0,5,0,8,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step251828 : Forces 13 101 12 [2,4,9,0,1,11,5,0,8,0,7,3] [] Required := by
  refine priced 10000 [(909,p 0xc98a493250710830841478c41852082902),(4546,p 0xa5284210)] ?_
  decide +kernel

theorem step251829 : Forces 13 101 12 [2,4,9,0,1,0,5,11,8,0,7,3] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c5205a8e4c931478a41852082902),(323,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step348141 : Forces 13 101 13 [2,4,9,0,1,0,5,0,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step348142 : Forces 13 101 13 [2,4,9,12,1,0,5,0,8,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step348143 : Forces 13 101 13 [2,4,9,0,1,12,5,0,8,11,7,3] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step348144 : Forces 13 101 13 [2,4,9,0,1,0,5,12,8,11,7,3] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step251830 : Forces 13 101 12 [2,4,9,0,1,0,5,0,8,11,7,3] [] Required := by
  refine splitGap ?_ step348141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348142⟩, True.intro⟩, step348143⟩, True.intro⟩, step348144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164646 : Forces 13 101 11 [2,4,9,0,1,0,5,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step251826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251827⟩, True.intro⟩, step251828⟩, True.intro⟩, step251829⟩, True.intro⟩, step251830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98643 : Forces 13 101 10 [2,4,9,0,1,0,5,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step164646
  decide +kernel

theorem step98644 : Forces 13 101 10 [2,4,0,9,1,0,5,0,8,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98645 : Forces 13 101 10 [2,4,0,0,1,9,5,0,8,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98646 : Forces 13 101 10 [2,4,0,0,1,0,5,9,8,0,7,3] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step98647 : Forces 13 101 10 [2,4,0,0,1,0,5,0,8,9,7,3] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48268 : Forces 13 101 9 [2,4,0,0,1,0,5,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step98642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98643⟩, step98644⟩, True.intro⟩, step98645⟩, True.intro⟩, step98646⟩, True.intro⟩, step98647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48269 : Forces 13 101 9 [2,4,0,0,1,0,5,0,0,8,7,3] [] Required := by
  refine priced 10000 [(833,p 0x195ca41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21099 : Forces 13 101 8 [2,4,0,0,1,0,5,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step48263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48264⟩, step48265⟩, True.intro⟩, step48266⟩, True.intro⟩, step48267⟩, step48268⟩, step48269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9646 : Forces 13 101 7 [2,4,0,0,1,0,5,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step21092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21093⟩, step21094⟩, True.intro⟩, step21095⟩, True.intro⟩, step21096⟩, step21097⟩, step21098⟩, step21099⟩, True.intro⟩
  decide +kernel

theorem step3760 : Forces 13 101 6 [2,4,0,0,1,0,5,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9646
  decide +kernel

end Pure13L101
