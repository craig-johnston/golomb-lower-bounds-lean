import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47892 : Forces 13 101 9 [6,1,0,0,4,0,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47893 : Forces 13 101 9 [6,1,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x65965344831468a41852082902),(1,p 0x6594d344831468a41852082902),(3,p 0x6534d13c63142908),(3,p 0x25291e318c)] ?_
  decide +kernel

theorem step47894 : Forces 13 101 9 [6,1,0,8,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x6596534c831439882c518828c2),(286,p 0x6594d144831439882c518820c2)] ?_
  decide +kernel

theorem step98018 : Forces 13 101 10 [6,1,0,0,4,8,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step98019 : Forces 13 101 10 [6,1,9,0,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(635,p 0x32cb2990730839478c41862083102),(317,p 0x329a278e73073942908),(1111,p 0x65344739c2108),(2858,p 0x9a239ce)] ?_
  decide +kernel

theorem step98020 : Forces 13 101 10 [6,1,0,9,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x32cb2992730839439c82c518828c2),(286,p 0x32ca6890730739439c82c518820c2),(286,p 0x2d4a2239ce)] ?_
  decide +kernel

theorem step98021 : Forces 13 101 10 [6,1,0,0,4,8,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(323,p 0x32cb2520e250612828f34618828c2),(322,p 0x32cb24a0e250610828f34618828c2),(323,p 0xcaa990838d1c318818c2),(645,p 0xcaa990838b1c318818c2)] ?_
  decide +kernel

theorem step163970 : Forces 13 101 11 [6,1,0,0,4,8,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163971 : Forces 13 101 11 [6,1,10,0,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0992730939478c41862083102),(2,p 0xca64a504473982908),(3,p 0xc92948739c2108),(4,p 0x94a439ce)] ?_
  decide +kernel

theorem step163972 : Forces 13 101 11 [6,1,0,10,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step163973 : Forces 13 101 11 [6,1,0,0,4,8,10,9,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163974 : Forces 13 101 11 [6,1,0,0,4,8,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x19314918a41524e612728f34618828c2),(715,p 0x64a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step163975 : Forces 13 101 11 [6,1,0,0,4,8,0,9,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x12948739c48e18c4),(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step98022 : Forces 13 101 10 [6,1,0,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step163970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163971⟩, step163972⟩, True.intro⟩, True.intro⟩, step163973⟩, True.intro⟩, step163974⟩, step163975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98023 : Forces 13 101 10 [6,1,0,0,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x32629265324e612728f34618828c2),(357,p 0x3262924d11ce60e728b1c318818c2),(358,p 0x3252924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step98024 : Forces 13 101 10 [6,1,0,0,4,8,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step47895 : Forces 13 101 9 [6,1,0,0,4,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98019⟩, step98020⟩, True.intro⟩, True.intro⟩, step98021⟩, step98022⟩, step98023⟩, step98024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98025 : Forces 13 101 10 [6,1,0,0,4,0,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98026 : Forces 13 101 10 [6,1,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x32ca64a0e44731468a41852082102),(1667,p 0x329a6420e3c63142908),(833,p 0x264210),(834,p 0x4a52)] ?_
  decide +kernel

theorem step98027 : Forces 13 101 10 [6,1,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 9997 [(690,p 0x32cb24a0e4c831439882c518828c2),(344,p 0x32cae4a0e44831439882c518828c2),(345,p 0x32990840f18c50e18c4)] ?_
  decide +kernel

theorem step163976 : Forces 13 101 11 [6,1,0,0,4,9,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step163977 : Forces 13 101 11 [6,1,10,0,4,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step163978 : Forces 13 101 11 [6,1,0,10,4,9,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2c9483894184a0a34518828c2),(588,p 0xcb2b928388418420a2c518828c2),(589,p 0x32aa6420e1c318818c2)] ?_
  decide +kernel

theorem step163979 : Forces 13 101 11 [6,1,0,0,4,9,8,10,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250912 : Forces 13 101 12 [6,1,0,0,4,9,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250913 : Forces 13 101 12 [6,1,11,0,4,9,8,0,10,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0xc98a493250710830841478c41862082902),(2500,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step250914 : Forces 13 101 12 [6,1,0,11,4,9,8,0,10,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x64c524c928389418420a2c518828c2),(555,p 0x64c524a928388418420a2c518820c2),(185,p 0x19314926420e1c318818c2)] ?_
  decide +kernel

theorem step250915 : Forces 13 101 12 [6,1,0,0,4,9,8,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step250916 : Forces 13 101 12 [6,1,0,0,4,9,8,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step163980 : Forces 13 101 11 [6,1,0,0,4,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step250912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250913⟩, step250914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250915⟩, True.intro⟩, step250916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163981 : Forces 13 101 11 [6,1,0,0,4,9,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step98028 : Forces 13 101 10 [6,1,0,0,4,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step163976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163977⟩, step163978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163979⟩, step163980⟩, step163981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163982 : Forces 13 101 11 [6,1,0,0,4,0,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step163983 : Forces 13 101 11 [6,1,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step163984 : Forces 13 101 11 [6,1,0,10,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step163985 : Forces 13 101 11 [6,1,0,0,4,10,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250917 : Forces 13 101 12 [6,1,0,0,4,0,8,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step403160 : Forces 13 101 14 [6,1,11,0,4,0,8,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403161 : Forces 13 101 14 [6,1,11,13,4,0,8,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step403162 : Forces 13 101 14 [6,1,11,0,4,13,8,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step403163 : Forces 13 101 14 [6,1,11,0,4,0,8,9,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347767 : Forces 13 101 13 [6,1,11,0,4,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step403160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403161⟩, True.intro⟩, step403162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250918 : Forces 13 101 12 [6,1,11,0,4,0,8,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step347767
  decide +kernel

theorem step250919 : Forces 13 101 12 [6,1,0,11,4,0,8,9,10,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step250920 : Forces 13 101 12 [6,1,0,0,4,11,8,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step250921 : Forces 13 101 12 [6,1,0,0,4,0,8,9,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163986 : Forces 13 101 11 [6,1,0,0,4,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step250917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250918⟩, step250919⟩, True.intro⟩, step250920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163987 : Forces 13 101 11 [6,1,0,0,4,0,8,9,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xc98940a49c990628f2c518828c2),(384,p 0xc98940a49c890628f2c518828c2),(769,p 0x4c94a078c628b1c318818c2),(385,p 0x4a523c631458e18c4)] ?_
  decide +kernel

theorem step98029 : Forces 13 101 10 [6,1,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step163982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163983⟩, step163984⟩, True.intro⟩, step163985⟩, True.intro⟩, True.intro⟩, step163986⟩, step163987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163988 : Forces 13 101 11 [6,1,0,0,4,0,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347768 : Forces 13 101 13 [6,1,10,0,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347769 : Forces 13 101 13 [6,1,10,12,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403164 : Forces 13 101 14 [6,1,10,0,4,12,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403165 : Forces 13 101 14 [6,1,10,13,4,12,8,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step431738 : Forces 13 101 15 [6,1,10,0,4,12,8,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431739 : Forces 13 101 15 [6,1,10,14,4,12,8,13,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431740 : Forces 13 101 15 [6,1,10,0,4,12,8,13,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step403166 : Forces 13 101 14 [6,1,10,0,4,12,8,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step431738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403167 : Forces 13 101 14 [6,1,10,0,4,12,8,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step347770 : Forces 13 101 13 [6,1,10,0,4,12,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step403164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403166⟩, True.intro⟩, step403167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403168 : Forces 13 101 14 [6,1,10,0,4,0,8,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403169 : Forces 13 101 14 [6,1,10,13,4,0,8,12,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step403170 : Forces 13 101 14 [6,1,10,0,4,13,8,12,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step403171 : Forces 13 101 14 [6,1,10,0,4,0,8,12,9,13,3,2] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step347771 : Forces 13 101 13 [6,1,10,0,4,0,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step403168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403169⟩, True.intro⟩, step403170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347772 : Forces 13 101 13 [6,1,10,0,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step250922 : Forces 13 101 12 [6,1,10,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step347768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347769⟩, True.intro⟩, step347770⟩, True.intro⟩, step347771⟩, True.intro⟩, step347772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163989 : Forces 13 101 11 [6,1,10,0,4,0,8,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step250922
  decide +kernel

theorem step163990 : Forces 13 101 11 [6,1,0,10,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step250923 : Forces 13 101 12 [6,1,0,0,4,10,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250924 : Forces 13 101 12 [6,1,11,0,4,10,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step250925 : Forces 13 101 12 [6,1,0,11,4,10,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x64c524c928389418420a2c518828c2),(555,p 0x64c524a928388418420a2c518820c2),(185,p 0x19314926420e1c318818c2)] ?_
  decide +kernel

theorem step250926 : Forces 13 101 12 [6,1,0,0,4,10,8,11,9,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x326292314814a38f34618828c2),(715,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step250927 : Forces 13 101 12 [6,1,0,0,4,10,8,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step163991 : Forces 13 101 11 [6,1,0,0,4,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step250923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250924⟩, step250925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250926⟩, True.intro⟩, step250927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250928 : Forces 13 101 12 [6,1,0,0,4,0,8,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step250929 : Forces 13 101 12 [6,1,11,0,4,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step250930 : Forces 13 101 12 [6,1,0,11,4,0,8,10,9,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step250931 : Forces 13 101 12 [6,1,0,0,4,11,8,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step250932 : Forces 13 101 12 [6,1,0,0,4,0,8,10,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163992 : Forces 13 101 11 [6,1,0,0,4,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step250928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250929⟩, step250930⟩, True.intro⟩, step250931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163993 : Forces 13 101 11 [6,1,0,0,4,0,8,0,9,10,3,2] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98030 : Forces 13 101 10 [6,1,0,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step163988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163989⟩, step163990⟩, True.intro⟩, step163991⟩, True.intro⟩, step163992⟩, True.intro⟩, step163993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98031 : Forces 13 101 10 [6,1,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 9999 [(769,p 0x1964941c890628f2c518828c2),(385,p 0x194c841c78e628b1c318818c2),(384,p 0x134c841c78c628b1c318818c2),(385,p 0x9a2420e3c631458e18c4)] ?_
  decide +kernel

theorem step47896 : Forces 13 101 9 [6,1,0,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98026⟩, step98027⟩, True.intro⟩, step98028⟩, True.intro⟩, step98029⟩, step98030⟩, step98031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98032 : Forces 13 101 10 [6,1,0,0,4,0,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98033 : Forces 13 101 10 [6,1,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98941344831468a41852082902),(555,p 0x32c94941344831468a41852082902),(1111,p 0x5494a479a318a),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step98034 : Forces 13 101 10 [6,1,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step163994 : Forces 13 101 11 [6,1,0,0,4,9,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163995 : Forces 13 101 11 [6,1,10,0,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0990730839468c41862082902),(1333,p 0xca64a504473982908),(1333,p 0x94a439ce)] ?_
  decide +kernel

theorem step163996 : Forces 13 101 11 [6,1,0,10,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step163997 : Forces 13 101 11 [6,1,0,0,4,9,10,8,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163998 : Forces 13 101 11 [6,1,0,0,4,9,0,8,10,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x19314918a41524e612728f34618828c2),(715,p 0x64a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step163999 : Forces 13 101 11 [6,1,0,0,4,9,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step98035 : Forces 13 101 10 [6,1,0,0,4,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step163994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163995⟩, step163996⟩, True.intro⟩, True.intro⟩, step163997⟩, True.intro⟩, step163998⟩, step163999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164000 : Forces 13 101 11 [6,1,0,0,4,0,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164001 : Forces 13 101 11 [6,1,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step164002 : Forces 13 101 11 [6,1,0,10,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step164003 : Forces 13 101 11 [6,1,0,0,4,10,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164004 : Forces 13 101 11 [6,1,0,0,4,0,9,8,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164005 : Forces 13 101 11 [6,1,0,0,4,0,9,8,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xc98940a49c990628f2c518828c2),(384,p 0xc98940a49c890628f2c518828c2),(769,p 0x4c94a078c628b1c318818c2),(385,p 0x4a523c631458e18c4)] ?_
  decide +kernel

theorem step98036 : Forces 13 101 10 [6,1,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step164000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164001⟩, step164002⟩, True.intro⟩, step164003⟩, True.intro⟩, True.intro⟩, step164004⟩, step164005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98037 : Forces 13 101 10 [6,1,0,0,4,0,0,8,9,0,3,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step98038 : Forces 13 101 10 [6,1,0,0,4,0,0,8,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x19312826890628d2c518820c2),(1,p 0x1294913c631458e18c4)] ?_
  decide +kernel

theorem step47897 : Forces 13 101 9 [6,1,0,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step98032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98033⟩, step98034⟩, True.intro⟩, step98035⟩, step98036⟩, True.intro⟩, step98037⟩, step98038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98039 : Forces 13 101 10 [6,1,0,0,4,0,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step98040 : Forces 13 101 10 [6,1,9,0,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629255344731468a41852082902),(1,p 0x14a5113c63182108),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step98041 : Forces 13 101 10 [6,1,0,9,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x3262926534c731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step164006 : Forces 13 101 11 [6,1,0,0,4,9,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step164007 : Forces 13 101 11 [6,1,10,0,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x19314932990730839468c41862082902),(666,p 0xc98a49344739839ca2c420c2104),(2000,p 0x2239ce)] ?_
  decide +kernel

theorem step164008 : Forces 13 101 11 [6,1,0,10,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932a92730939439c834618828c2),(1,p 0xc98a4934c739839ca24418818c2)] ?_
  decide +kernel

theorem step250933 : Forces 13 101 12 [6,1,0,0,4,9,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431741 : Forces 13 101 15 [6,1,11,0,4,9,10,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431742 : Forces 13 101 15 [6,1,11,14,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step444362 : Forces 13 101 16 [6,1,11,0,4,9,10,14,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444363 : Forces 13 101 16 [6,1,11,15,4,9,10,14,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step444364 : Forces 13 101 16 [6,1,11,0,4,9,10,14,8,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step431743 : Forces 13 101 15 [6,1,11,0,4,9,10,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step444362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431744 : Forces 13 101 15 [6,1,11,0,4,9,10,0,8,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step403172 : Forces 13 101 14 [6,1,11,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step431741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431743⟩, True.intro⟩, step431744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347773 : Forces 13 101 13 [6,1,11,0,4,9,10,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step403172
  decide +kernel

theorem step250934 : Forces 13 101 12 [6,1,11,0,4,9,10,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step347773
  decide +kernel

theorem step250935 : Forces 13 101 12 [6,1,0,11,4,9,10,0,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x64c524c928389418420a2c518828c2),(555,p 0x64c524a928388418420a2c518820c2),(185,p 0x19314926420e1c318818c2)] ?_
  decide +kernel

theorem step250936 : Forces 13 101 12 [6,1,0,0,4,9,10,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step250937 : Forces 13 101 12 [6,1,0,0,4,9,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step164009 : Forces 13 101 11 [6,1,0,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step250933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250934⟩, step250935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250936⟩, True.intro⟩, step250937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164010 : Forces 13 101 11 [6,1,0,0,4,9,0,10,8,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x19314918a41524e612728f34618828c2),(715,p 0x64a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step164011 : Forces 13 101 11 [6,1,0,0,4,9,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step98042 : Forces 13 101 10 [6,1,0,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step164006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164007⟩, step164008⟩, True.intro⟩, True.intro⟩, step164009⟩, step164010⟩, True.intro⟩, step164011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164012 : Forces 13 101 11 [6,1,0,0,4,0,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347774 : Forces 13 101 13 [6,1,10,0,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347775 : Forces 13 101 13 [6,1,10,12,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403173 : Forces 13 101 14 [6,1,10,0,4,12,9,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403174 : Forces 13 101 14 [6,1,10,13,4,12,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step403175 : Forces 13 101 14 [6,1,10,0,4,12,9,13,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step403176 : Forces 13 101 14 [6,1,10,0,4,12,9,0,8,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step347776 : Forces 13 101 13 [6,1,10,0,4,12,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step403173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403175⟩, True.intro⟩, step403176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403177 : Forces 13 101 14 [6,1,10,0,4,0,9,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403178 : Forces 13 101 14 [6,1,10,13,4,0,9,12,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step403179 : Forces 13 101 14 [6,1,10,0,4,13,9,12,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step403180 : Forces 13 101 14 [6,1,10,0,4,0,9,12,8,13,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step347777 : Forces 13 101 13 [6,1,10,0,4,0,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step403177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403178⟩, True.intro⟩, step403179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347778 : Forces 13 101 13 [6,1,10,0,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step250938 : Forces 13 101 12 [6,1,10,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step347774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347775⟩, True.intro⟩, step347776⟩, True.intro⟩, step347777⟩, True.intro⟩, step347778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164013 : Forces 13 101 11 [6,1,10,0,4,0,9,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step250938
  decide +kernel

theorem step164014 : Forces 13 101 11 [6,1,0,10,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step250939 : Forces 13 101 12 [6,1,0,0,4,10,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403181 : Forces 13 101 14 [6,1,11,0,4,10,9,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403182 : Forces 13 101 14 [6,1,11,13,4,10,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444365 : Forces 13 101 16 [6,1,11,0,4,10,9,13,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444366 : Forces 13 101 16 [6,1,11,15,4,10,9,13,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step444367 : Forces 13 101 16 [6,1,11,0,4,10,9,13,8,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step431745 : Forces 13 101 15 [6,1,11,0,4,10,9,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step444365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403183 : Forces 13 101 14 [6,1,11,0,4,10,9,13,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step431745
  decide +kernel

theorem step403184 : Forces 13 101 14 [6,1,11,0,4,10,9,0,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347779 : Forces 13 101 13 [6,1,11,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step403181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403183⟩, True.intro⟩, step403184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250940 : Forces 13 101 12 [6,1,11,0,4,10,9,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step347779
  decide +kernel

theorem step250941 : Forces 13 101 12 [6,1,0,11,4,10,9,0,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x64c524c928389418420a2c518828c2),(555,p 0x64c524a928388418420a2c518820c2),(185,p 0x19314926420e1c318818c2)] ?_
  decide +kernel

theorem step250942 : Forces 13 101 12 [6,1,0,0,4,10,9,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step250943 : Forces 13 101 12 [6,1,0,0,4,10,9,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step164015 : Forces 13 101 11 [6,1,0,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step250939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250940⟩, step250941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250942⟩, True.intro⟩, step250943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164016 : Forces 13 101 11 [6,1,0,0,4,0,9,10,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164017 : Forces 13 101 11 [6,1,0,0,4,0,9,0,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98043 : Forces 13 101 10 [6,1,0,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step164012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164013⟩, step164014⟩, True.intro⟩, step164015⟩, True.intro⟩, step164016⟩, True.intro⟩, step164017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98044 : Forces 13 101 10 [6,1,0,0,4,0,0,9,8,0,3,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step98045 : Forces 13 101 10 [6,1,0,0,4,0,0,0,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47898 : Forces 13 101 9 [6,1,0,0,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step98039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98040⟩, step98041⟩, True.intro⟩, step98042⟩, step98043⟩, step98044⟩, True.intro⟩, step98045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47899 : Forces 13 101 9 [6,1,0,0,4,0,0,0,0,8,3,2] [] Required := by
  refine priced 10003 [(556,p 0x32caa890628d2c518828c2),(555,p 0x329a278e628d1c318818c2),(1667,p 0x1344f34631458e18c4)] ?_
  decide +kernel

theorem step20906 : Forces 13 101 8 [6,1,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step47892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47893⟩, step47894⟩, True.intro⟩, step47895⟩, step47896⟩, step47897⟩, step47898⟩, step47899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9297 : Forces 13 101 7 [6,1,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20906
  decide +kernel

theorem step9298 : Forces 13 101 7 [0,1,6,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2caa992628f18830a410b),(294,p 0xcb2ba6890628f14830a410b),(294,p 0xcb2ba6890628d14830a410b),(589,p 0x1955344f1cc50a4207),(3823,p 0x3)] ?_
  decide +kernel

theorem step9299 : Forces 13 101 7 [0,1,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 100 [(1,p 0xcb2ca6990628831078e310b),(8,p 0xcb2ca6990628731058a310b),(1,p 0xcb29a6890628731058a310b),(1,p 0xcb28a288e62863104883109),(46,p 0x3)] ?_
  decide +kernel

theorem step9300 : Forces 13 101 7 [0,1,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2ca649cc24e51e68c310b),(715,p 0xcaa9a239cc1ce5163863107)] ?_
  decide +kernel

theorem step9301 : Forces 13 101 7 [0,1,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(238,p 0xcb2c98839324c51e68c310b),(238,p 0xcb2b92839120c51e58a310b),(476,p 0xcb2a92839120c51a58a3109),(477,p 0xcaa990838f1cc5163863107)] ?_
  decide +kernel

theorem step9302 : Forces 13 101 7 [0,1,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504d320c51e58a310b),(834,p 0xca64a5044f18c5163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step9303 : Forces 13 101 7 [0,1,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e68c310d),(123,p 0xc98a4994d324c51e68c310d),(247,p 0xc98a4994d324c51e68a310b),(618,p 0xc98a4934cf1cc5165863107),(4197,p 0x3)] ?_
  decide +kernel

theorem step9304 : Forces 13 101 7 [0,1,0,0,4,0,0,0,0,6,3,2] [] Required := by
  refine priced 10002 [(75,p 0x65955320c51e68a310b),(298,p 0x65955320c51e58a310b),(75,p 0x6594d320c51e58a310b),(74,p 0x6594d120c51e58a310b),(299,p 0x6594d120c51a58a310b),(75,p 0x65545120c51a58a3107),(149,p 0x55344f1cc51a3863107),(373,p 0x55144f1cc5163863107),(149,p 0x4d13cf18c5163863107),(75,p 0xe7385),(3358,p 0x3)] ?_
  decide +kernel

end Pure13L101
