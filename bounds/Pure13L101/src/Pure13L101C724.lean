import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31210 : Forces 13 101 9 [1,0,0,0,6,7,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step121313 : Forces 13 101 11 [1,8,0,0,6,7,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step121314 : Forces 13 101 11 [1,8,10,0,6,7,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x19653250712830841478c41842082102),(1333,p 0x6534c841c2908),(667,p 0x65344841c2908),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step121315 : Forces 13 101 11 [1,8,0,10,6,7,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(952,p 0xcb29928389418420a2c418820c2),(477,p 0x6594c941c420c24418820c2),(476,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step121316 : Forces 13 101 11 [1,8,0,0,6,7,4,10,0,0,2,3] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e25261292913c618830c2),(186,p 0x1964c4a0624e252612929134518828c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step281849 : Forces 13 101 13 [1,8,0,0,6,7,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411997 : Forces 13 101 15 [1,8,12,0,6,7,4,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411998 : Forces 13 101 15 [1,8,12,14,6,7,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step435769 : Forces 13 101 16 [1,8,12,0,6,7,4,14,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435770 : Forces 13 101 16 [1,8,12,15,6,7,4,14,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step435771 : Forces 13 101 16 [1,8,12,0,6,7,4,14,10,15,2,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step411999 : Forces 13 101 15 [1,8,12,0,6,7,4,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step435769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412000 : Forces 13 101 15 [1,8,12,0,6,7,4,0,10,14,2,3] [] Required := by
  refine priced 2 [(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step364735 : Forces 13 101 14 [1,8,12,0,6,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411999⟩, True.intro⟩, step412000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281850 : Forces 13 101 13 [1,8,12,0,6,7,4,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364735
  decide +kernel

theorem step281851 : Forces 13 101 13 [1,8,0,12,6,7,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928388418420a2c418820c2),(834,p 0x64c5249928388418420a2c318818c2)] ?_
  decide +kernel

theorem step281852 : Forces 13 101 13 [1,8,0,0,6,7,4,12,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xc98a48f2c318818c2)] ?_
  decide +kernel

theorem step281853 : Forces 13 101 13 [1,8,0,0,6,7,4,0,10,12,2,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step193409 : Forces 13 101 12 [1,8,0,0,6,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281850⟩, step281851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281852⟩, True.intro⟩, step281853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121317 : Forces 13 101 11 [1,8,0,0,6,7,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193409
  decide +kernel

theorem step121318 : Forces 13 101 11 [1,8,0,0,6,7,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step66124 : Forces 13 101 10 [1,8,0,0,6,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121314⟩, step121315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121316⟩, step121317⟩, step121318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31211 : Forces 13 101 9 [1,8,0,0,6,7,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66124
  decide +kernel

theorem step66125 : Forces 13 101 10 [1,0,8,0,6,7,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step66126 : Forces 13 101 10 [1,9,8,0,6,7,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step66127 : Forces 13 101 10 [1,0,8,9,6,7,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step66128 : Forces 13 101 10 [1,0,8,0,6,7,4,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step121319 : Forces 13 101 11 [1,0,8,0,6,7,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121320 : Forces 13 101 11 [1,10,8,0,6,7,4,0,9,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121321 : Forces 13 101 11 [1,0,8,10,6,7,4,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121322 : Forces 13 101 11 [1,0,8,0,6,7,4,10,9,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121323 : Forces 13 101 11 [1,0,8,0,6,7,4,0,9,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0xa92838d14830e1882),(1177,p 0xa92838b14830e1882),(588,p 0x890838b14830e1882)] ?_
  decide +kernel

theorem step66129 : Forces 13 101 10 [1,0,8,0,6,7,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121320⟩, True.intro⟩, step121321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121322⟩, True.intro⟩, step121323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66130 : Forces 13 101 10 [1,0,8,0,6,7,4,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31212 : Forces 13 101 9 [1,0,8,0,6,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66126⟩, True.intro⟩, step66127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66128⟩, step66129⟩, step66130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31213 : Forces 13 101 9 [1,0,0,8,6,7,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step31214 : Forces 13 101 9 [1,0,0,0,6,7,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step66131 : Forces 13 101 10 [1,0,0,0,6,7,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step281854 : Forces 13 101 13 [1,9,0,0,6,7,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step412001 : Forces 13 101 15 [1,9,12,0,6,7,4,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412002 : Forces 13 101 15 [1,9,12,14,6,7,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step412003 : Forces 13 101 15 [1,9,12,0,6,7,4,14,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step412004 : Forces 13 101 15 [1,9,12,0,6,7,4,0,8,14,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step364736 : Forces 13 101 14 [1,9,12,0,6,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step412001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412003⟩, True.intro⟩, step412004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281855 : Forces 13 101 13 [1,9,12,0,6,7,4,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364736
  decide +kernel

theorem step281856 : Forces 13 101 13 [1,9,0,12,6,7,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928388418420a2c418820c2),(834,p 0x64c5249928388418420a2c318818c2)] ?_
  decide +kernel

theorem step281857 : Forces 13 101 13 [1,9,0,0,6,7,4,12,8,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x64c5246290314718a3133c618830c2),(277,p 0xc98a48d24318818c2)] ?_
  decide +kernel

theorem step281858 : Forces 13 101 13 [1,9,0,0,6,7,4,0,8,12,2,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step193410 : Forces 13 101 12 [1,9,0,0,6,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281855⟩, step281856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281857⟩, True.intro⟩, step281858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121324 : Forces 13 101 11 [1,9,0,0,6,7,4,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193410
  decide +kernel

theorem step66132 : Forces 13 101 10 [1,9,0,0,6,7,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121324
  decide +kernel

theorem step121325 : Forces 13 101 11 [1,0,9,0,6,7,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121326 : Forces 13 101 11 [1,10,9,0,6,7,4,0,8,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121327 : Forces 13 101 11 [1,0,9,10,6,7,4,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121328 : Forces 13 101 11 [1,0,9,0,6,7,4,10,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step121329 : Forces 13 101 11 [1,0,9,0,6,7,4,0,8,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0xa92838d14830e1882),(1177,p 0xa92838b14830e1882),(588,p 0x890838b14830e1882)] ?_
  decide +kernel

theorem step66133 : Forces 13 101 10 [1,0,9,0,6,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121326⟩, True.intro⟩, step121327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121328⟩, True.intro⟩, step121329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66134 : Forces 13 101 10 [1,0,0,9,6,7,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66135 : Forces 13 101 10 [1,0,0,0,6,7,4,9,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step66136 : Forces 13 101 10 [1,0,0,0,6,7,4,0,8,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31215 : Forces 13 101 9 [1,0,0,0,6,7,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step66131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66132⟩, step66133⟩, step66134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66135⟩, True.intro⟩, step66136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31216 : Forces 13 101 9 [1,0,0,0,6,7,4,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step14181 : Forces 13 101 8 [1,0,0,0,6,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31211⟩, step31212⟩, step31213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31214⟩, step31215⟩, step31216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31217 : Forces 13 101 9 [1,0,0,0,6,0,4,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step121330 : Forces 13 101 11 [1,8,0,0,6,0,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step281859 : Forces 13 101 13 [1,8,10,0,6,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step281860 : Forces 13 101 13 [1,8,10,12,6,0,4,7,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281861 : Forces 13 101 13 [1,8,10,0,6,12,4,7,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281862 : Forces 13 101 13 [1,8,10,0,6,0,4,7,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364737 : Forces 13 101 14 [1,8,10,0,6,0,4,7,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step364738 : Forces 13 101 14 [1,8,10,13,6,0,4,7,0,12,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step364739 : Forces 13 101 14 [1,8,10,0,6,13,4,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step364740 : Forces 13 101 14 [1,8,10,0,6,0,4,7,13,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step281863 : Forces 13 101 13 [1,8,10,0,6,0,4,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step364737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364738⟩, True.intro⟩, step364739⟩, True.intro⟩, True.intro⟩, step364740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193411 : Forces 13 101 12 [1,8,10,0,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281860⟩, True.intro⟩, step281861⟩, True.intro⟩, True.intro⟩, step281862⟩, step281863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121331 : Forces 13 101 11 [1,8,10,0,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193411
  decide +kernel

theorem step281864 : Forces 13 101 13 [1,8,0,10,6,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364741 : Forces 13 101 14 [1,8,12,10,6,0,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364742 : Forces 13 101 14 [1,8,12,10,6,13,4,7,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step364743 : Forces 13 101 14 [1,8,12,10,6,0,4,7,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step412005 : Forces 13 101 15 [1,8,12,10,6,0,4,7,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step412006 : Forces 13 101 15 [1,8,12,10,6,14,4,7,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step412007 : Forces 13 101 15 [1,8,12,10,6,0,4,7,14,13,2,3] [] Required := by
  refine collision 1 5 7 11 36 ?_
  decide +kernel

theorem step364744 : Forces 13 101 14 [1,8,12,10,6,0,4,7,0,13,2,3] [] Required := by
  refine splitGap ?_ step412005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412006⟩, True.intro⟩, True.intro⟩, step412007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281865 : Forces 13 101 13 [1,8,12,10,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364742⟩, True.intro⟩, True.intro⟩, step364743⟩, step364744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281866 : Forces 13 101 13 [1,8,0,10,6,12,4,7,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281867 : Forces 13 101 13 [1,8,0,10,6,0,4,7,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step364745 : Forces 13 101 14 [1,8,0,10,6,0,4,7,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435772 : Forces 13 101 16 [1,8,13,10,6,0,4,7,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435773 : Forces 13 101 16 [1,8,13,10,6,15,4,7,0,12,2,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step435774 : Forces 13 101 16 [1,8,13,10,6,0,4,7,15,12,2,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step412008 : Forces 13 101 15 [1,8,13,10,6,0,4,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step435772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435773⟩, True.intro⟩, True.intro⟩, step435774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364746 : Forces 13 101 14 [1,8,13,10,6,0,4,7,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412008
  decide +kernel

theorem step364747 : Forces 13 101 14 [1,8,0,10,6,13,4,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step364748 : Forces 13 101 14 [1,8,0,10,6,0,4,7,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step281868 : Forces 13 101 13 [1,8,0,10,6,0,4,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step364745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364746⟩, True.intro⟩, True.intro⟩, step364747⟩, True.intro⟩, True.intro⟩, step364748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193412 : Forces 13 101 12 [1,8,0,10,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281865⟩, True.intro⟩, True.intro⟩, step281866⟩, True.intro⟩, True.intro⟩, step281867⟩, step281868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121332 : Forces 13 101 11 [1,8,0,10,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193412
  decide +kernel

theorem step121333 : Forces 13 101 11 [1,8,0,0,6,10,4,7,0,0,2,3] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e25261292913c618830c2),(186,p 0x1964c4a0624e252612929134518828c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step121334 : Forces 13 101 11 [1,8,0,0,6,0,4,7,10,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step121335 : Forces 13 101 11 [1,8,0,0,6,0,4,7,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step66137 : Forces 13 101 10 [1,8,0,0,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121331⟩, step121332⟩, True.intro⟩, step121333⟩, True.intro⟩, True.intro⟩, step121334⟩, step121335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31218 : Forces 13 101 9 [1,8,0,0,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66137
  decide +kernel

theorem step66138 : Forces 13 101 10 [1,0,8,0,6,0,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step281869 : Forces 13 101 13 [1,9,8,0,6,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step281870 : Forces 13 101 13 [1,9,8,12,6,0,4,7,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281871 : Forces 13 101 13 [1,9,8,0,6,12,4,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step364749 : Forces 13 101 14 [1,9,8,0,6,0,4,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364750 : Forces 13 101 14 [1,9,8,13,6,0,4,7,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step364751 : Forces 13 101 14 [1,9,8,0,6,13,4,7,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step364752 : Forces 13 101 14 [1,9,8,0,6,0,4,7,12,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281872 : Forces 13 101 13 [1,9,8,0,6,0,4,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step364749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364750⟩, True.intro⟩, step364751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281873 : Forces 13 101 13 [1,9,8,0,6,0,4,7,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193413 : Forces 13 101 12 [1,9,8,0,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281870⟩, True.intro⟩, step281871⟩, True.intro⟩, True.intro⟩, step281872⟩, step281873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121336 : Forces 13 101 11 [1,9,8,0,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193413
  decide +kernel

theorem step66139 : Forces 13 101 10 [1,9,8,0,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121336
  decide +kernel

theorem step121337 : Forces 13 101 11 [1,0,8,9,6,0,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step121338 : Forces 13 101 11 [1,10,8,9,6,0,4,7,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121339 : Forces 13 101 11 [1,0,8,9,6,10,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121340 : Forces 13 101 11 [1,0,8,9,6,0,4,7,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step121341 : Forces 13 101 11 [1,0,8,9,6,0,4,7,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66140 : Forces 13 101 10 [1,0,8,9,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121339⟩, True.intro⟩, True.intro⟩, step121340⟩, step121341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66141 : Forces 13 101 10 [1,0,8,0,6,9,4,7,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66142 : Forces 13 101 10 [1,0,8,0,6,0,4,7,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66143 : Forces 13 101 10 [1,0,8,0,6,0,4,7,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31219 : Forces 13 101 9 [1,0,8,0,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step66138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66139⟩, True.intro⟩, step66140⟩, True.intro⟩, step66141⟩, True.intro⟩, True.intro⟩, step66142⟩, step66143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66144 : Forces 13 101 10 [1,0,0,8,6,0,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step281874 : Forces 13 101 13 [1,9,0,8,6,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364753 : Forces 13 101 14 [1,9,12,8,6,0,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364754 : Forces 13 101 14 [1,9,12,8,6,13,4,7,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step364755 : Forces 13 101 14 [1,9,12,8,6,0,4,7,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step445749 : Forces 13 101 17 [1,9,12,8,6,0,4,7,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445750 : Forces 13 101 17 [1,9,12,8,6,16,4,7,0,13,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step445751 : Forces 13 101 17 [1,9,12,8,6,0,4,7,16,13,2,3] [] Required := by
  refine collision 1 4 8 10 29 ?_
  decide +kernel

theorem step435775 : Forces 13 101 16 [1,9,12,8,6,0,4,7,0,13,2,3] [] Required := by
  refine splitGap ?_ step445749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445750⟩, True.intro⟩, True.intro⟩, step445751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412009 : Forces 13 101 15 [1,9,12,8,6,0,4,7,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435775
  decide +kernel

theorem step364756 : Forces 13 101 14 [1,9,12,8,6,0,4,7,0,13,2,3] [] Required := by
  refine advance 3 5 ?_ step412009
  decide +kernel

theorem step281875 : Forces 13 101 13 [1,9,12,8,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364754⟩, True.intro⟩, True.intro⟩, step364755⟩, step364756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281876 : Forces 13 101 13 [1,9,0,8,6,12,4,7,0,0,2,3] [] Required := by
  refine priced 9998 [(789,p 0x32c98940b49c4a4c3c518828c2),(132,p 0x195494a04a4e2c418820c2),(395,p 0xb52818c6)] ?_
  decide +kernel

theorem step281877 : Forces 13 101 13 [1,9,0,8,6,0,4,7,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step281878 : Forces 13 101 13 [1,9,0,8,6,0,4,7,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step193414 : Forces 13 101 12 [1,9,0,8,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281875⟩, True.intro⟩, True.intro⟩, step281876⟩, True.intro⟩, True.intro⟩, step281877⟩, step281878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121342 : Forces 13 101 11 [1,9,0,8,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193414
  decide +kernel

theorem step66145 : Forces 13 101 10 [1,9,0,8,6,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121342
  decide +kernel

theorem step66146 : Forces 13 101 10 [1,0,9,8,6,0,4,7,0,0,2,3] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb25250252722418a1cc4162882),(208,p 0x1925290a1082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step66147 : Forces 13 101 10 [1,0,0,8,6,9,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step66148 : Forces 13 101 10 [1,0,0,8,6,0,4,7,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66149 : Forces 13 101 10 [1,0,0,8,6,0,4,7,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31220 : Forces 13 101 9 [1,0,0,8,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step66144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66145⟩, step66146⟩, True.intro⟩, True.intro⟩, step66147⟩, True.intro⟩, True.intro⟩, step66148⟩, step66149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31221 : Forces 13 101 9 [1,0,0,0,6,8,4,7,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31222 : Forces 13 101 9 [1,0,0,0,6,0,4,7,8,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step31223 : Forces 13 101 9 [1,0,0,0,6,0,4,7,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939320c51e6962882),(715,p 0x12948d18c51238a1082),(1428,p 0x18c61238a1082),(714,p 0x18c6)] ?_
  decide +kernel

theorem step14182 : Forces 13 101 8 [1,0,0,0,6,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step31217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31218⟩, step31219⟩, step31220⟩, True.intro⟩, step31221⟩, True.intro⟩, True.intro⟩, step31222⟩, step31223⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
