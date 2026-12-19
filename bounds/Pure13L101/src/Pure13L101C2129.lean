import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3865 : Forces 13 101 6 [4,3,0,0,1,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step3866 : Forces 13 101 6 [4,3,5,0,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1965955344831468a41852082902),(1,p 0xcaa9a279a318a),(1,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step3867 : Forces 13 101 6 [4,3,0,5,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(297,p 0x196596534c8314418834518828c2),(446,p 0x196596534c831439882c518828c2),(298,p 0x1965955344831439882c518828c2),(37,p 0x196595533c731439882c518828c2),(112,p 0x65929291e318c)] ?_
  decide +kernel

theorem step3868 : Forces 13 101 6 [4,3,0,0,1,5,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(606,p 0x1965965324e612728f34618830c2),(253,p 0x1965955120e610728d1c318818c2),(454,p 0x196554511ce60e728d1c318818c2),(606,p 0x1955344739c18c6),(303,p 0x32aa64210),(51,p 0x5294)] ?_
  decide +kernel

theorem step9825 : Forces 13 101 7 [4,3,0,0,1,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9826 : Forces 13 101 7 [4,3,6,0,1,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(952,p 0xcb2caa4a0e44831468a41852082902),(477,p 0xcb2aa64a0e3c73142908),(238,p 0xcb2aa6420e3c73142908),(238,p 0x6554d121071a318a),(238,p 0x32aa64210),(238,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step9827 : Forces 13 101 7 [4,3,0,6,1,0,5,0,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9828 : Forces 13 101 7 [4,3,0,0,1,6,5,0,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9829 : Forces 13 101 7 [4,3,0,0,1,0,5,6,0,0,0,2] [] Required := by
  refine priced 9998 [(538,p 0xcb2c98940c49c992629134518828c2),(154,p 0xcb2c94940a49c890628f2c518828c2),(154,p 0xcb2b94940949c890628d2c518828c2),(308,p 0x196494a478e628b1c318818c2),(461,p 0x19294a0e18c4)] ?_
  decide +kernel

theorem step9830 : Forces 13 101 7 [4,3,0,0,1,0,5,0,6,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0xcb262925ca41c992628f34518828c2),(666,p 0xcb262924c941c78e628b2c318818c2),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step9831 : Forces 13 101 7 [4,3,0,0,1,0,5,0,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b51964a41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step99066 : Forces 13 101 10 [4,3,0,0,1,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step165172 : Forces 13 101 11 [4,3,9,0,1,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step165173 : Forces 13 101 11 [4,3,9,10,1,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step165174 : Forces 13 101 11 [4,3,9,0,1,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step252378 : Forces 13 101 12 [4,3,9,0,1,0,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252379 : Forces 13 101 12 [4,3,9,11,1,0,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252380 : Forces 13 101 12 [4,3,9,0,1,11,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step403574 : Forces 13 101 14 [4,3,9,0,1,0,5,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403575 : Forces 13 101 14 [4,3,9,13,1,0,5,10,11,0,6,2] [] Required := by
  refine collision 1 5 6 9 26 ?_
  decide +kernel

theorem step403576 : Forces 13 101 14 [4,3,9,0,1,13,5,10,11,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78c41862082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step403577 : Forces 13 101 14 [4,3,9,0,1,0,5,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step348538 : Forces 13 101 13 [4,3,9,0,1,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step403574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403575⟩, True.intro⟩, step403576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252381 : Forces 13 101 12 [4,3,9,0,1,0,5,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step348538
  decide +kernel

theorem step252382 : Forces 13 101 12 [4,3,9,0,1,0,5,10,0,11,6,2] [] Required := by
  refine priced 10000 [(455,p 0x64b4a0524e44831468a41852082902),(454,p 0x64a4a04a4e44831468a41852082902),(909,p 0x2a4a503c73142908)] ?_
  decide +kernel

theorem step165175 : Forces 13 101 11 [4,3,9,0,1,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step252378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252379⟩, True.intro⟩, step252380⟩, True.intro⟩, True.intro⟩, step252381⟩, step252382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252383 : Forces 13 101 12 [4,3,9,0,1,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252384 : Forces 13 101 12 [4,3,9,11,1,0,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252385 : Forces 13 101 12 [4,3,9,0,1,11,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step252386 : Forces 13 101 12 [4,3,9,0,1,0,5,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step252387 : Forces 13 101 12 [4,3,9,0,1,0,5,0,10,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x1325071e398a2c520c2904),(1,p 0x26420e3c73142908),(1,p 0x4210)] ?_
  decide +kernel

theorem step165176 : Forces 13 101 11 [4,3,9,0,1,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step252383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252384⟩, True.intro⟩, step252385⟩, True.intro⟩, step252386⟩, True.intro⟩, step252387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165177 : Forces 13 101 11 [4,3,9,0,1,0,5,0,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step99067 : Forces 13 101 10 [4,3,9,0,1,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step165172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165173⟩, True.intro⟩, step165174⟩, True.intro⟩, step165175⟩, step165176⟩, step165177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99068 : Forces 13 101 10 [4,3,0,9,1,0,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(149,p 0x32cb2620e4c931441883c618830c2),(150,p 0x32cb2520e44831439882c518828c2),(746,p 0x32cae4a0e44831439882c518828c2),(298,p 0x5d321081a318a),(150,p 0x2a4a52)] ?_
  decide +kernel

theorem step99069 : Forces 13 101 10 [4,3,0,0,1,9,5,0,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x32cb2520e25061282913c618830c2),(2,p 0xca6990838b1c318818c2),(3,p 0x65344841c58e18c4),(6,p 0x4a52)] ?_
  decide +kernel

theorem step165178 : Forces 13 101 11 [4,3,0,0,1,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252388 : Forces 13 101 12 [4,3,10,0,1,0,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252389 : Forces 13 101 12 [4,3,10,11,1,0,5,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252390 : Forces 13 101 12 [4,3,10,0,1,11,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step252391 : Forces 13 101 12 [4,3,10,0,1,0,5,9,11,0,6,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252392 : Forces 13 101 12 [4,3,10,0,1,0,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step165179 : Forces 13 101 11 [4,3,10,0,1,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step252388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252389⟩, True.intro⟩, step252390⟩, True.intro⟩, True.intro⟩, step252391⟩, step252392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165180 : Forces 13 101 11 [4,3,0,10,1,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a05a4e4c9314418834518828c2),(790,p 0x1964b4a04a4e44831439882c518828c2),(263,p 0x324a5234631418c6)] ?_
  decide +kernel

theorem step165181 : Forces 13 101 11 [4,3,0,0,1,10,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step165182 : Forces 13 101 11 [4,3,0,0,1,0,5,9,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165183 : Forces 13 101 11 [4,3,0,0,1,0,5,9,0,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628f2c518828c2),(417,p 0x5494a078e628b1c318818c2),(417,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step99070 : Forces 13 101 10 [4,3,0,0,1,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step165178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165179⟩, step165180⟩, True.intro⟩, step165181⟩, True.intro⟩, True.intro⟩, step165182⟩, step165183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165184 : Forces 13 101 11 [4,3,0,0,1,0,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252393 : Forces 13 101 12 [4,3,10,0,1,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252394 : Forces 13 101 12 [4,3,10,11,1,0,5,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252395 : Forces 13 101 12 [4,3,10,0,1,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step252396 : Forces 13 101 12 [4,3,10,0,1,0,5,11,9,0,6,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252397 : Forces 13 101 12 [4,3,10,0,1,0,5,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step165185 : Forces 13 101 11 [4,3,10,0,1,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step252393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252394⟩, True.intro⟩, step252395⟩, True.intro⟩, step252396⟩, True.intro⟩, step252397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165186 : Forces 13 101 11 [4,3,0,10,1,0,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x193149324a0e4c831439882c518828c2),(555,p 0x1931492e4a0e44831439882c518828c2),(278,p 0x294a1a318a),(278,p 0x5294)] ?_
  decide +kernel

theorem step165187 : Forces 13 101 11 [4,3,0,0,1,10,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x19314932620e25061282913c718838c2),(67,p 0x193149264a0e210610828f34518828c2),(267,p 0x193149264a0e210610828f2c318818c2),(1000,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step165188 : Forces 13 101 11 [4,3,0,0,1,0,5,10,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165189 : Forces 13 101 11 [4,3,0,0,1,0,5,0,9,10,6,2] [] Required := by
  refine priced 10001 [(556,p 0x64a41c890628f2c518828c2),(277,p 0x54941c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step99071 : Forces 13 101 10 [4,3,0,0,1,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step165184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165185⟩, step165186⟩, True.intro⟩, step165187⟩, True.intro⟩, step165188⟩, True.intro⟩, step165189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99072 : Forces 13 101 10 [4,3,0,0,1,0,5,0,0,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1964a41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48543 : Forces 13 101 9 [4,3,0,0,1,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step99066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99067⟩, step99068⟩, True.intro⟩, step99069⟩, True.intro⟩, step99070⟩, step99071⟩, step99072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21253 : Forces 13 101 8 [4,3,0,0,1,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48543
  decide +kernel

theorem step9832 : Forces 13 101 7 [4,3,0,0,1,0,5,0,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21253
  decide +kernel

theorem step3869 : Forces 13 101 6 [4,3,0,0,1,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9826⟩, step9827⟩, True.intro⟩, step9828⟩, True.intro⟩, step9829⟩, step9830⟩, step9831⟩, step9832⟩, True.intro⟩
  decide +kernel

theorem step9833 : Forces 13 101 7 [4,3,0,0,1,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step9834 : Forces 13 101 7 [4,3,6,0,1,0,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0xcb2c98941544831468c41852082902),(208,p 0xcb2c98941344831468c41852082902),(417,p 0xcb2c94941344831468a41852082902),(1041,p 0x195494a489a318a),(209,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step9835 : Forces 13 101 7 [4,3,0,6,1,0,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9836 : Forces 13 101 7 [4,3,0,0,1,6,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9837 : Forces 13 101 7 [4,3,0,0,1,0,6,5,0,0,0,2] [] Required := by
  refine priced 9998 [(538,p 0xcb2c98940c49c992629134518828c2),(154,p 0xcb2c94940a49c890628f2c518828c2),(154,p 0xcb2b94940949c890628d2c518828c2),(308,p 0x196494a478e628b1c318818c2),(461,p 0x19294a0e18c4)] ?_
  decide +kernel

theorem step9838 : Forces 13 101 7 [4,3,0,0,1,0,0,5,6,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832a92629334618830c2),(60,p 0xcb2629231482a992628f34618830c2),(758,p 0xcb2629231482a990628d2c518828c2),(90,p 0x65729492688c628b24418820c2),(163,p 0xc5ac78c63091c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9839 : Forces 13 101 7 [4,3,0,0,1,0,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0xc98b51931282a890628f34518828c2),(769,p 0xc98b51525282278e628b1c318818c2),(770,p 0x5ad6)] ?_
  decide +kernel

theorem step99073 : Forces 13 101 10 [4,3,0,0,1,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step99074 : Forces 13 101 10 [4,3,9,0,1,0,0,5,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x32c9894154c931478c41862082902),(2,p 0x3299294113463142908)] ?_
  decide +kernel

theorem step99075 : Forces 13 101 10 [4,3,0,9,1,0,0,5,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x32c9894134c8314418834518828c2),(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step99076 : Forces 13 101 10 [4,3,0,0,1,9,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(385,p 0x32c98941724e612729134618830c2),(384,p 0x32c98941524e612728f34518828c2),(193,p 0x3299294111ce60e728b1c318818c2),(961,p 0xa52818c6),(385,p 0x5294)] ?_
  decide +kernel

theorem step165190 : Forces 13 101 11 [4,3,0,0,1,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252398 : Forces 13 101 12 [4,3,10,0,1,0,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252399 : Forces 13 101 12 [4,3,10,11,1,0,9,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252400 : Forces 13 101 12 [4,3,10,0,1,11,9,5,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252401 : Forces 13 101 12 [4,3,10,0,1,0,9,5,11,0,6,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252402 : Forces 13 101 12 [4,3,10,0,1,0,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step165191 : Forces 13 101 11 [4,3,10,0,1,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step252398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252399⟩, True.intro⟩, step252400⟩, True.intro⟩, True.intro⟩, step252401⟩, step252402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165192 : Forces 13 101 11 [4,3,0,10,1,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a05a4e4c9314418834518828c2),(790,p 0x1964b4a04a4e44831439882c518828c2),(263,p 0x324a5234631418c6)] ?_
  decide +kernel

theorem step165193 : Forces 13 101 11 [4,3,0,0,1,10,9,5,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step165194 : Forces 13 101 11 [4,3,0,0,1,0,9,5,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165195 : Forces 13 101 11 [4,3,0,0,1,0,9,5,0,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628f2c518828c2),(834,p 0x4c94a078e628b1c318818c2)] ?_
  decide +kernel

theorem step99077 : Forces 13 101 10 [4,3,0,0,1,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step165190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165191⟩, step165192⟩, True.intro⟩, step165193⟩, True.intro⟩, True.intro⟩, step165194⟩, step165195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99078 : Forces 13 101 10 [4,3,0,0,1,0,0,5,9,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step165196 : Forces 13 101 11 [4,3,0,0,1,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step165197 : Forces 13 101 11 [4,3,10,0,1,0,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165198 : Forces 13 101 11 [4,3,0,10,1,0,0,5,0,9,6,2] [] Required := by
  refine priced 10003 [(256,p 0xc9894134c8314418834618830c2),(513,p 0xc9894134c831439882c518828c2),(257,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step165199 : Forces 13 101 11 [4,3,0,0,1,10,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(323,p 0xc98941524e612729134618828c2),(322,p 0xc98941524e612728f34618828c2),(323,p 0xa9294111ce60e728b1c318818c2),(645,p 0x13252810738b1c318818c2)] ?_
  decide +kernel

theorem step165200 : Forces 13 101 11 [4,3,0,0,1,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step165201 : Forces 13 101 11 [4,3,0,0,1,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step99079 : Forces 13 101 10 [4,3,0,0,1,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step165196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165197⟩, step165198⟩, True.intro⟩, step165199⟩, step165200⟩, True.intro⟩, step165201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48544 : Forces 13 101 9 [4,3,0,0,1,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step99073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99074⟩, step99075⟩, True.intro⟩, step99076⟩, step99077⟩, True.intro⟩, step99078⟩, step99079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21254 : Forces 13 101 8 [4,3,0,0,1,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48544
  decide +kernel

theorem step9840 : Forces 13 101 7 [4,3,0,0,1,0,0,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21254
  decide +kernel

theorem step3870 : Forces 13 101 6 [4,3,0,0,1,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step9833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9834⟩, step9835⟩, True.intro⟩, step9836⟩, step9837⟩, True.intro⟩, step9838⟩, step9839⟩, step9840⟩, True.intro⟩
  decide +kernel

theorem step3871 : Forces 13 101 6 [4,3,0,0,1,0,0,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1964c524caa992628f34618828c2),(1,p 0x1964c5249a678e628b2c318818c2)] ?_
  decide +kernel

theorem step3872 : Forces 13 101 6 [4,3,0,0,1,0,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(82,p 0x19316a32caa890628f34618828c2),(656,p 0x19316a32caa890628f2c518828c2),(82,p 0x19316a32ca6890628d2c518828c2),(82,p 0x19316a2a9a278e628d1c318818c2),(164,p 0x19316a2a9a278e628b1c318818c2),(409,p 0x19316a2a8a278e628b1c318818c2),(164,p 0x19316a2a89e68c628b1c318818c2),(164,p 0x5ad621081a318a)] ?_
  decide +kernel

theorem step3873 : Forces 13 101 6 [4,3,0,0,1,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step1303 : Forces 13 101 5 [4,3,0,0,1,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3866⟩, step3867⟩, True.intro⟩, step3868⟩, step3869⟩, step3870⟩, step3871⟩, step3872⟩, step3873⟩, True.intro⟩
  decide +kernel

theorem step1304 : Forces 13 101 5 [0,3,4,0,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(88,p 0x32cb2cae992628f1c830c410d),(175,p 0x32cb2cae992628d18830a410b),(88,p 0x32cb2caa992628d18830a410b),(175,p 0x32cb2caa990628d18830a410b),(88,p 0x32cb2aa6890628d18830a410b),(877,p 0x196554d13c731458a4187),(351,p 0xcaa9a278c6307),(790,p 0x16b583)] ?_
  decide +kernel

theorem step1305 : Forces 13 101 5 [0,3,0,4,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(906,p 0x32cb2ca6990628731058a310b),(30,p 0x32cb29a2890628731058a310b),(146,p 0x32cae8a2890628731058a310b),(29,p 0x32cae8a278e628731058a310b),(263,p 0x196494a478c6305)] ?_
  decide +kernel

theorem step1306 : Forces 13 101 5 [0,3,0,0,1,4,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(215,p 0x32cb2ca649cc24e51e68c310d),(430,p 0x32cb2ca649cc20e51e58a310b),(968,p 0x32caa9a239cc1ce51a3863107),(107,p 0x32a92948739c3863105),(215,p 0x195494a43863105),(108,p 0x316b129485)] ?_
  decide +kernel

theorem step1307 : Forces 13 101 5 [0,3,0,0,1,0,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x32cb2a94839120c51e58a310b),(834,p 0x32caa992838f1cc5163863107),(1666,p 0x16b585)] ?_
  decide +kernel

theorem step1308 : Forces 13 101 5 [0,3,0,0,1,0,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(263,p 0x32cb2625055324c51e68c310b),(263,p 0x32cb2625055320c51e58a310b),(263,p 0x32cb262504d120c51e58a310b),(790,p 0x32ca64a5044f18c5163863107),(526,p 0x16b585)] ?_
  decide +kernel

theorem step1309 : Forces 13 101 5 [0,3,0,0,1,0,0,0,4,0,0,2] [] Required := by
  refine priced 10003 [(536,p 0x32c98a49955324c51e68c310b),(357,p 0x32c98a4954d11cc51a58a3109),(357,p 0x32c98a4934cf1cc5163863107),(60,p 0x18b58739c3863107),(119,p 0x316b0e7385)] ?_
  decide +kernel

theorem step1310 : Forces 13 101 5 [0,3,0,0,1,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d465955120c51e58a310b),(278,p 0x3262d455344f1cc5163863107),(278,p 0x3262d45513cf1cc5163863107),(278,p 0x3262d44d13cf18c5163863107),(277,p 0x21080c6305)] ?_
  decide +kernel

end Pure13L101
