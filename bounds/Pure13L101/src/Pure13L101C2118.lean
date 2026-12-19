import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9741 : Forces 13 101 7 [3,4,0,0,1,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9742 : Forces 13 101 7 [3,4,6,0,1,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(952,p 0xcb2caa4a0e44831468a41852082902),(477,p 0xcb2aa64a0e3c73142908),(238,p 0xcb2aa6420e3c73142908),(238,p 0x6554d121071a318a),(238,p 0x32aa64210),(238,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step9743 : Forces 13 101 7 [3,4,0,6,1,0,5,0,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9744 : Forces 13 101 7 [3,4,0,0,1,6,5,0,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step48386 : Forces 13 101 9 [3,4,0,0,1,0,5,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step48387 : Forces 13 101 9 [3,4,8,0,1,0,5,6,0,0,0,2] [] Required := by
  refine priced 10000 [(263,p 0x65964c4a0624e4c931478a41852082902),(526,p 0x65964a4a0524e44831478a41852082902),(527,p 0x19655252812939120c5162906),(526,p 0x325294)] ?_
  decide +kernel

theorem step48388 : Forces 13 101 9 [3,4,0,8,1,0,5,6,0,0,0,2] [] Required := by
  refine priced 10003 [(118,p 0x65964c4a04a4e4c831441883c618830c2),(823,p 0x65964c4a04a4e4c831439882c518828c2),(118,p 0x65954a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48389 : Forces 13 101 9 [3,4,0,0,1,8,5,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb26250252712930f2c518828c2),(1,p 0x19659252812938d24418820c2),(1,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step48390 : Forces 13 101 9 [3,4,0,0,1,0,5,6,8,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48391 : Forces 13 101 9 [3,4,0,0,1,0,5,6,0,8,0,2] [] Required := by
  refine priced 9999 [(143,p 0x64c5a8c98940c49c992628f34518828c2),(143,p 0x64c5a8c96940a49c890628f2c518828c2),(428,p 0x64c5a8c94940a49c890628f2c518828c2),(143,p 0x64c5a8c94940a49c890628d2c518828c2),(714,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step98823 : Forces 13 101 10 [3,4,0,0,1,0,5,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step348336 : Forces 13 101 13 [3,4,9,0,1,0,5,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step348337 : Forces 13 101 13 [3,4,9,12,1,0,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step348338 : Forces 13 101 13 [3,4,9,0,1,12,5,6,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348339 : Forces 13 101 13 [3,4,9,0,1,0,5,6,12,0,8,2] [] Required := by
  refine priced 9998 [(76,p 0xc98a48c520628e54a31499041882084102),(687,p 0xc98a48c5205a8e4c931478a41852082902),(153,p 0x64c52462904c831478a41852082902)] ?_
  decide +kernel

theorem step431849 : Forces 13 101 15 [3,4,9,0,1,0,5,6,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step431850 : Forces 13 101 15 [3,4,9,14,1,0,5,6,0,12,8,2] [] Required := by
  refine priced 20 [(2,p 0xc98940a49c89062873103186),(1,p 0x1a318a)] ?_
  decide +kernel

theorem step431851 : Forces 13 101 15 [3,4,9,0,1,14,5,6,0,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step431852 : Forces 13 101 15 [3,4,9,0,1,0,5,6,14,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step403417 : Forces 13 101 14 [3,4,9,0,1,0,5,6,0,12,8,2] [] Required := by
  refine splitGap ?_ step431849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431850⟩, True.intro⟩, step431851⟩, True.intro⟩, True.intro⟩, step431852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348340 : Forces 13 101 13 [3,4,9,0,1,0,5,6,0,12,8,2] [] Required := by
  refine advance 1 3 ?_ step403417
  decide +kernel

theorem step252101 : Forces 13 101 12 [3,4,9,0,1,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step348336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348337⟩, True.intro⟩, step348338⟩, True.intro⟩, True.intro⟩, step348339⟩, step348340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164897 : Forces 13 101 11 [3,4,9,0,1,0,5,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step252101
  decide +kernel

theorem step98824 : Forces 13 101 10 [3,4,9,0,1,0,5,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step164897
  decide +kernel

theorem step98825 : Forces 13 101 10 [3,4,0,9,1,0,5,6,0,0,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98826 : Forces 13 101 10 [3,4,0,0,1,9,5,6,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98827 : Forces 13 101 10 [3,4,0,0,1,0,5,6,9,0,8,2] [] Required := by
  refine priced 10000 [(294,p 0x19314918a40b51c992628f34518828c2),(147,p 0x19314918a40a51c890628f2c518828c2),(147,p 0xc98a48b520890628f2c518828c2),(294,p 0xc98a48b520890628d2c518828c2),(589,p 0xc52878e628b1c318818c2)] ?_
  decide +kernel

theorem step98828 : Forces 13 101 10 [3,4,0,0,1,0,5,6,0,9,8,2] [] Required := by
  refine priced 10000 [(625,p 0xc98940b49c992629134518828c2),(208,p 0xc94940a49c890628f2c518828c2),(209,p 0x94a478e628b1c318818c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step48392 : Forces 13 101 9 [3,4,0,0,1,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step98823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98824⟩, step98825⟩, True.intro⟩, step98826⟩, True.intro⟩, True.intro⟩, step98827⟩, step98828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21186 : Forces 13 101 8 [3,4,0,0,1,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step48386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48387⟩, step48388⟩, True.intro⟩, step48389⟩, True.intro⟩, True.intro⟩, step48390⟩, step48391⟩, step48392⟩, True.intro⟩
  decide +kernel

theorem step9745 : Forces 13 101 7 [3,4,0,0,1,0,5,6,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step21186
  decide +kernel

theorem step48393 : Forces 13 101 9 [3,4,0,0,1,0,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48394 : Forces 13 101 9 [3,4,8,0,1,0,5,0,6,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x65931492e520e4c931478c41852082902),(2,p 0x65931492a520e44831468a41852082902),(2,p 0x659294926420e3c73142908)] ?_
  decide +kernel

theorem step48395 : Forces 13 101 9 [3,4,0,8,1,0,5,0,6,0,0,2] [] Required := by
  refine priced 10003 [(118,p 0x659314932520e4c931441883c718838c2),(79,p 0x6593149324a0e4c8314398834518828c2),(630,p 0x6593149324a0e4c831439882c518828c2),(118,p 0x65931492e4a0e4c831439882c518828c2),(79,p 0x6593149264a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step48396 : Forces 13 101 9 [3,4,0,0,1,8,5,0,6,0,0,2] [] Required := by
  refine priced 10000 [(750,p 0x659314932520e250612828f34618828c2),(83,p 0x1964c524992838b1c318818c2),(334,p 0x6592d4912840b1c318818c2),(166,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step48397 : Forces 13 101 9 [3,4,0,0,1,0,5,8,6,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48398 : Forces 13 101 9 [3,4,0,0,1,0,5,0,6,8,0,2] [] Required := by
  refine priced 10000 [(417,p 0x64c5a862d264b41c992628f34518828c2),(208,p 0x64c5a862d254a41c890628f34518828c2),(208,p 0x64c5a862d254941c78e628d2c518828c2),(625,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98829 : Forces 13 101 10 [3,4,0,0,1,0,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252102 : Forces 13 101 12 [3,4,9,0,1,0,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252103 : Forces 13 101 12 [3,4,9,11,1,0,5,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252104 : Forces 13 101 12 [3,4,9,0,1,11,5,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step252105 : Forces 13 101 12 [3,4,9,0,1,0,5,11,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step252106 : Forces 13 101 12 [3,4,9,0,1,0,5,0,6,11,8,2] [] Required := by
  refine priced 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step164898 : Forces 13 101 11 [3,4,9,0,1,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step252102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252103⟩, True.intro⟩, step252104⟩, True.intro⟩, step252105⟩, True.intro⟩, step252106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98830 : Forces 13 101 10 [3,4,9,0,1,0,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step164898
  decide +kernel

theorem step98831 : Forces 13 101 10 [3,4,0,9,1,0,5,0,6,0,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98832 : Forces 13 101 10 [3,4,0,0,1,9,5,0,6,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98833 : Forces 13 101 10 [3,4,0,0,1,0,5,9,6,0,8,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step98834 : Forces 13 101 10 [3,4,0,0,1,0,5,0,6,9,8,2] [] Required := by
  refine priced 10000 [(278,p 0x64b41c890628f2c518828c2),(555,p 0x5c941c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48399 : Forces 13 101 9 [3,4,0,0,1,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step98829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98830⟩, step98831⟩, True.intro⟩, step98832⟩, True.intro⟩, step98833⟩, True.intro⟩, step98834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21187 : Forces 13 101 8 [3,4,0,0,1,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step48393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48394⟩, step48395⟩, True.intro⟩, step48396⟩, True.intro⟩, step48397⟩, True.intro⟩, step48398⟩, step48399⟩, True.intro⟩
  decide +kernel

theorem step9746 : Forces 13 101 7 [3,4,0,0,1,0,5,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step21187
  decide +kernel

theorem step9747 : Forces 13 101 7 [3,4,0,0,1,0,5,0,0,6,0,2] [] Required := by
  refine priced 9999 [(95,p 0xc98b51964c41c992628f2c518828c2),(95,p 0xc98b51964b41c890628f2c518828c2),(572,p 0xc98b51954a41c890628f2c518828c2),(95,p 0xc98b51954a41c890628d2c518828c2),(762,p 0xc98b5154c841c78e628b1c318818c2),(1143,p 0x5ad6)] ?_
  decide +kernel

theorem step98835 : Forces 13 101 10 [3,4,0,0,1,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164899 : Forces 13 101 11 [3,4,9,0,1,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step164900 : Forces 13 101 11 [3,4,9,10,1,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step164901 : Forces 13 101 11 [3,4,9,0,1,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step252107 : Forces 13 101 12 [3,4,9,0,1,0,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252108 : Forces 13 101 12 [3,4,9,11,1,0,5,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252109 : Forces 13 101 12 [3,4,9,0,1,11,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step348341 : Forces 13 101 13 [3,4,9,0,1,0,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348342 : Forces 13 101 13 [3,4,9,12,1,0,5,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step348343 : Forces 13 101 13 [3,4,9,0,1,12,5,10,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step431853 : Forces 13 101 15 [3,4,9,0,1,0,5,10,11,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431854 : Forces 13 101 15 [3,4,9,14,1,0,5,10,11,12,6,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step431855 : Forces 13 101 15 [3,4,9,0,1,14,5,10,11,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step403418 : Forces 13 101 14 [3,4,9,0,1,0,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step431853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431854⟩, True.intro⟩, step431855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348344 : Forces 13 101 13 [3,4,9,0,1,0,5,10,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step403418
  decide +kernel

theorem step252110 : Forces 13 101 12 [3,4,9,0,1,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step348341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348342⟩, True.intro⟩, step348343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348345 : Forces 13 101 13 [3,4,9,0,1,0,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348346 : Forces 13 101 13 [3,4,9,12,1,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step348347 : Forces 13 101 13 [3,4,9,0,1,12,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step431856 : Forces 13 101 15 [3,4,9,0,1,0,5,10,12,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431857 : Forces 13 101 15 [3,4,9,14,1,0,5,10,12,11,6,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step431858 : Forces 13 101 15 [3,4,9,0,1,14,5,10,12,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step403419 : Forces 13 101 14 [3,4,9,0,1,0,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step431856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431857⟩, True.intro⟩, step431858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348348 : Forces 13 101 13 [3,4,9,0,1,0,5,10,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step403419
  decide +kernel

theorem step252111 : Forces 13 101 12 [3,4,9,0,1,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step348345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348346⟩, True.intro⟩, step348347⟩, True.intro⟩, True.intro⟩, step348348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164902 : Forces 13 101 11 [3,4,9,0,1,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step252107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252108⟩, True.intro⟩, step252109⟩, True.intro⟩, True.intro⟩, step252110⟩, step252111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252112 : Forces 13 101 12 [3,4,9,0,1,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252113 : Forces 13 101 12 [3,4,9,11,1,0,5,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252114 : Forces 13 101 12 [3,4,9,0,1,11,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step252115 : Forces 13 101 12 [3,4,9,0,1,0,5,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step348349 : Forces 13 101 13 [3,4,9,0,1,0,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step348350 : Forces 13 101 13 [3,4,9,12,1,0,5,0,10,11,6,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step348351 : Forces 13 101 13 [3,4,9,0,1,12,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step348352 : Forces 13 101 13 [3,4,9,0,1,0,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step252116 : Forces 13 101 12 [3,4,9,0,1,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step348349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348350⟩, True.intro⟩, step348351⟩, True.intro⟩, step348352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164903 : Forces 13 101 11 [3,4,9,0,1,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step252112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252113⟩, True.intro⟩, step252114⟩, True.intro⟩, step252115⟩, True.intro⟩, step252116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164904 : Forces 13 101 11 [3,4,9,0,1,0,5,0,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step98836 : Forces 13 101 10 [3,4,9,0,1,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step164899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164900⟩, True.intro⟩, step164901⟩, True.intro⟩, step164902⟩, step164903⟩, step164904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98837 : Forces 13 101 10 [3,4,0,9,1,0,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(149,p 0x32cb2620e4c931441883c618830c2),(150,p 0x32cb2520e44831439882c518828c2),(746,p 0x32cae4a0e44831439882c518828c2),(298,p 0x5d321081a318a),(150,p 0x2a4a52)] ?_
  decide +kernel

theorem step98838 : Forces 13 101 10 [3,4,0,0,1,9,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(222,p 0x32ca64a0e210610828f34518828c2),(889,p 0x32ca64a0e210610828f2c318818c2),(1111,p 0xca6990838b1c318818c2),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step164905 : Forces 13 101 11 [3,4,0,0,1,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164906 : Forces 13 101 11 [3,4,10,0,1,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step164907 : Forces 13 101 11 [3,4,0,10,1,0,5,9,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step164908 : Forces 13 101 11 [3,4,0,0,1,10,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164909 : Forces 13 101 11 [3,4,0,0,1,0,5,9,10,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step252117 : Forces 13 101 12 [3,4,0,0,1,0,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252118 : Forces 13 101 12 [3,4,11,0,1,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252119 : Forces 13 101 12 [3,4,0,11,1,0,5,9,0,10,6,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step252120 : Forces 13 101 12 [3,4,0,0,1,11,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step252121 : Forces 13 101 12 [3,4,0,0,1,0,5,9,11,10,6,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164910 : Forces 13 101 11 [3,4,0,0,1,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step252117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252118⟩, step252119⟩, True.intro⟩, step252120⟩, True.intro⟩, True.intro⟩, step252121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98839 : Forces 13 101 10 [3,4,0,0,1,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step164905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164906⟩, step164907⟩, True.intro⟩, step164908⟩, True.intro⟩, True.intro⟩, step164909⟩, step164910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164911 : Forces 13 101 11 [3,4,0,0,1,0,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252122 : Forces 13 101 12 [3,4,10,0,1,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252123 : Forces 13 101 12 [3,4,10,11,1,0,5,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252124 : Forces 13 101 12 [3,4,10,0,1,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step348353 : Forces 13 101 13 [3,4,10,0,1,0,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348354 : Forces 13 101 13 [3,4,10,12,1,0,5,11,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step348355 : Forces 13 101 13 [3,4,10,0,1,12,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step348356 : Forces 13 101 13 [3,4,10,0,1,0,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step252125 : Forces 13 101 12 [3,4,10,0,1,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step348353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348354⟩, True.intro⟩, step348355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252126 : Forces 13 101 12 [3,4,10,0,1,0,5,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step164912 : Forces 13 101 11 [3,4,10,0,1,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step252122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252123⟩, True.intro⟩, step252124⟩, True.intro⟩, step252125⟩, True.intro⟩, step252126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164913 : Forces 13 101 11 [3,4,0,10,1,0,5,0,9,0,6,2] [] Required := by
  refine priced 9997 [(357,p 0x193149325a0e4c9314418834518828c2),(714,p 0x1931492a4a0e44831439882c518828c2),(1072,p 0x5294)] ?_
  decide +kernel

theorem step164914 : Forces 13 101 11 [3,4,0,0,1,10,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x19314932620e25061282913c718838c2),(67,p 0x193149264a0e210610828f34518828c2),(267,p 0x193149264a0e210610828f2c318818c2),(1000,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step164915 : Forces 13 101 11 [3,4,0,0,1,0,5,10,9,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step252127 : Forces 13 101 12 [3,4,0,0,1,0,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252128 : Forces 13 101 12 [3,4,11,0,1,0,5,0,9,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252129 : Forces 13 101 12 [3,4,0,11,1,0,5,0,9,10,6,2] [] Required := by
  refine priced 10001 [(952,p 0x2e520e44831439882c518828c2),(477,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step252130 : Forces 13 101 12 [3,4,0,0,1,11,5,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step252131 : Forces 13 101 12 [3,4,0,0,1,0,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step164916 : Forces 13 101 11 [3,4,0,0,1,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step252127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252128⟩, step252129⟩, True.intro⟩, step252130⟩, True.intro⟩, step252131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98840 : Forces 13 101 10 [3,4,0,0,1,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step164911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164912⟩, step164913⟩, True.intro⟩, step164914⟩, True.intro⟩, step164915⟩, True.intro⟩, step164916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164917 : Forces 13 101 11 [3,4,0,0,1,0,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164918 : Forces 13 101 11 [3,4,10,0,1,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step164919 : Forces 13 101 11 [3,4,0,10,1,0,5,0,0,9,6,2] [] Required := by
  refine priced 10002 [(1000,p 0xcae520e44831439882c518828c2),(143,p 0xca6420e3c731439882c318818c2),(286,p 0x9a2420e3c731418c6)] ?_
  decide +kernel

theorem step164920 : Forces 13 101 11 [3,4,0,0,1,10,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step164921 : Forces 13 101 11 [3,4,0,0,1,0,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step252132 : Forces 13 101 12 [3,4,0,0,1,0,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252133 : Forces 13 101 12 [3,4,11,0,1,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step252134 : Forces 13 101 12 [3,4,0,11,1,0,5,0,10,9,6,2] [] Required := by
  refine priced 10001 [(667,p 0x32520e44831439882c518828c2),(333,p 0x2a4a0e44831439882c518828c2),(500,p 0x890838f1cc50e18c4)] ?_
  decide +kernel

theorem step252135 : Forces 13 101 12 [3,4,0,0,1,11,5,0,10,9,6,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step252136 : Forces 13 101 12 [3,4,0,0,1,0,5,11,10,9,6,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164922 : Forces 13 101 11 [3,4,0,0,1,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step252132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252133⟩, step252134⟩, True.intro⟩, step252135⟩, True.intro⟩, step252136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98841 : Forces 13 101 10 [3,4,0,0,1,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step164917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164918⟩, step164919⟩, True.intro⟩, step164920⟩, True.intro⟩, step164921⟩, step164922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48400 : Forces 13 101 9 [3,4,0,0,1,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step98835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98836⟩, step98837⟩, True.intro⟩, step98838⟩, True.intro⟩, step98839⟩, step98840⟩, step98841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21188 : Forces 13 101 8 [3,4,0,0,1,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48400
  decide +kernel

theorem step9748 : Forces 13 101 7 [3,4,0,0,1,0,5,0,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21188
  decide +kernel

theorem step3824 : Forces 13 101 6 [3,4,0,0,1,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9742⟩, step9743⟩, True.intro⟩, step9744⟩, True.intro⟩, step9745⟩, step9746⟩, step9747⟩, step9748⟩, True.intro⟩
  decide +kernel

end Pure13L101
