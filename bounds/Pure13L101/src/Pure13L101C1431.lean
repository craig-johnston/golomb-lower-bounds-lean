import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8325 : Forces 13 101 7 [1,0,4,0,5,0,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step40110 : Forces 13 101 9 [1,6,4,0,5,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step40111 : Forces 13 101 9 [1,6,4,8,5,0,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step40112 : Forces 13 101 9 [1,6,4,0,5,8,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x65931492a992730739468c41852082902),(1923,p 0x32a94a4933c73982108),(385,p 0xcaa52924c739c2108),(385,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step83519 : Forces 13 101 10 [1,6,4,0,5,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83520 : Forces 13 101 10 [1,6,4,9,5,0,8,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83521 : Forces 13 101 10 [1,6,4,0,5,9,8,0,3,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0x32c98a497290712830941478c41862083102),(1333,p 0x32a94a4894202108),(1333,p 0x325294)] ?_
  decide +kernel

theorem step83522 : Forces 13 101 10 [1,6,4,0,5,0,8,9,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step83523 : Forces 13 101 10 [1,6,4,0,5,0,8,0,3,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e44731468a41842082102),(417,p 0x3262d431692a4a0e3c731468a41842082102),(417,p 0xc98b50c5a4a92838f1cc5162106),(1250,p 0x318c)] ?_
  decide +kernel

theorem step83524 : Forces 13 101 10 [1,6,4,0,5,0,8,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40113 : Forces 13 101 9 [1,6,4,0,5,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83520⟩, True.intro⟩, step83521⟩, True.intro⟩, step83522⟩, True.intro⟩, step83523⟩, step83524⟩, True.intro⟩
  decide +kernel

theorem step40114 : Forces 13 101 9 [1,6,4,0,5,0,0,8,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step40115 : Forces 13 101 9 [1,6,4,0,5,0,0,0,3,8,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40116 : Forces 13 101 9 [1,6,4,0,5,0,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18060 : Forces 13 101 8 [1,6,4,0,5,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40111⟩, True.intro⟩, step40112⟩, step40113⟩, step40114⟩, True.intro⟩, step40115⟩, step40116⟩, True.intro⟩
  decide +kernel

theorem step8326 : Forces 13 101 7 [1,6,4,0,5,0,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18060
  decide +kernel

theorem step8327 : Forces 13 101 7 [1,0,4,6,5,0,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step18061 : Forces 13 101 8 [1,0,4,0,5,6,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step18062 : Forces 13 101 8 [1,7,4,0,5,6,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step18063 : Forces 13 101 8 [1,0,4,7,5,6,0,0,3,0,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step18064 : Forces 13 101 8 [1,0,4,0,5,6,7,0,3,0,0,2] [] Required := by
  refine priced 10002 [(625,p 0x6593149325a0e290612828f1c831a3082),(156,p 0x1964c524990838b10830e1882),(782,p 0x1954a524421010840e1882)] ?_
  decide +kernel

theorem step18065 : Forces 13 101 8 [1,0,4,0,5,6,0,7,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step18066 : Forces 13 101 8 [1,0,4,0,5,6,0,0,3,7,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step40117 : Forces 13 101 9 [1,0,4,0,5,6,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step40118 : Forces 13 101 9 [1,8,4,0,5,6,0,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40119 : Forces 13 101 9 [1,0,4,8,5,6,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step40120 : Forces 13 101 9 [1,0,4,0,5,6,8,0,3,0,7,2] [] Required := by
  refine priced 10000 [(312,p 0x19314932520e250612828f1c831a3082),(313,p 0x19314932520e250612828f1c83162882),(625,p 0x64c524992838b10830e1882),(938,p 0xa1082)] ?_
  decide +kernel

theorem step40121 : Forces 13 101 9 [1,0,4,0,5,6,0,8,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step40122 : Forces 13 101 9 [1,0,4,0,5,6,0,0,3,8,7,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step18067 : Forces 13 101 8 [1,0,4,0,5,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40118⟩, True.intro⟩, step40119⟩, True.intro⟩, True.intro⟩, step40120⟩, step40121⟩, True.intro⟩, step40122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8328 : Forces 13 101 7 [1,0,4,0,5,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18062⟩, True.intro⟩, step18063⟩, True.intro⟩, True.intro⟩, step18064⟩, step18065⟩, True.intro⟩, step18066⟩, step18067⟩, True.intro⟩
  decide +kernel

theorem step18068 : Forces 13 101 8 [1,0,4,0,5,0,6,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step83525 : Forces 13 101 10 [1,7,4,0,5,0,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83526 : Forces 13 101 10 [1,7,4,9,5,0,6,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83527 : Forces 13 101 10 [1,7,4,0,5,9,6,0,3,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0x32c98a497290712830941478c41862083102),(1333,p 0x32a94a4894202108),(1333,p 0x325294)] ?_
  decide +kernel

theorem step83528 : Forces 13 101 10 [1,7,4,0,5,0,6,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83529 : Forces 13 101 10 [1,7,4,0,5,0,6,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83530 : Forces 13 101 10 [1,7,4,0,5,0,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40123 : Forces 13 101 9 [1,7,4,0,5,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83526⟩, True.intro⟩, step83527⟩, True.intro⟩, step83528⟩, True.intro⟩, step83529⟩, step83530⟩, True.intro⟩
  decide +kernel

theorem step18069 : Forces 13 101 8 [1,7,4,0,5,0,6,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40123
  decide +kernel

theorem step18070 : Forces 13 101 8 [1,0,4,7,5,0,6,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step18071 : Forces 13 101 8 [1,0,4,0,5,7,6,0,3,0,0,2] [] Required := by
  refine priced 10002 [(625,p 0x6593149325a0e290612828f1c831a3082),(156,p 0x1964c524990838b10830e1882),(782,p 0x1954a524421010840e1882)] ?_
  decide +kernel

theorem step18072 : Forces 13 101 8 [1,0,4,0,5,0,6,7,3,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step18073 : Forces 13 101 8 [1,0,4,0,5,0,6,0,3,7,0,2] [] Required := by
  refine priced 10000 [(263,p 0x64c5a862d264c41ca94628f1c831a3082),(1053,p 0x64c5a862d254941c78e628b1483122082),(263,p 0x316b12840f1cc50e1882),(263,p 0xc5ac318c)] ?_
  decide +kernel

theorem step40124 : Forces 13 101 9 [1,0,4,0,5,0,6,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step40125 : Forces 13 101 9 [1,8,4,0,5,0,6,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40126 : Forces 13 101 9 [1,0,4,8,5,0,6,0,3,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(658,p 0x64c52499283911cc5122082),(395,p 0x64a52499283911cc5122082)] ?_
  decide +kernel

theorem step144510 : Forces 13 101 11 [1,0,4,0,5,8,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144511 : Forces 13 101 11 [1,10,4,0,5,8,6,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144512 : Forces 13 101 11 [1,0,4,10,5,8,6,0,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step144513 : Forces 13 101 11 [1,0,4,0,5,8,6,10,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144514 : Forces 13 101 11 [1,0,4,0,5,8,6,0,3,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step83531 : Forces 13 101 10 [1,0,4,0,5,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144511⟩, True.intro⟩, step144512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144513⟩, True.intro⟩, step144514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40127 : Forces 13 101 9 [1,0,4,0,5,8,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83531
  decide +kernel

theorem step40128 : Forces 13 101 9 [1,0,4,0,5,0,6,8,3,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c992628d1883162882),(2,p 0xc98a48c520990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step40129 : Forces 13 101 9 [1,0,4,0,5,0,6,0,3,8,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step18074 : Forces 13 101 8 [1,0,4,0,5,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40125⟩, True.intro⟩, step40126⟩, True.intro⟩, step40127⟩, True.intro⟩, step40128⟩, True.intro⟩, step40129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8329 : Forces 13 101 7 [1,0,4,0,5,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18069⟩, True.intro⟩, step18070⟩, True.intro⟩, step18071⟩, True.intro⟩, step18072⟩, True.intro⟩, step18073⟩, step18074⟩, True.intro⟩
  decide +kernel

theorem step8330 : Forces 13 101 7 [1,0,4,0,5,0,0,6,3,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step8331 : Forces 13 101 7 [1,0,4,0,5,0,0,0,3,6,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step18075 : Forces 13 101 8 [1,0,4,0,5,0,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step18076 : Forces 13 101 8 [1,7,4,0,5,0,0,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18077 : Forces 13 101 8 [1,0,4,7,5,0,0,0,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x32629265544831439881cc3162882)] ?_
  decide +kernel

theorem step83532 : Forces 13 101 10 [1,0,4,0,5,7,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step222949 : Forces 13 101 12 [1,9,4,0,5,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222950 : Forces 13 101 12 [1,9,4,11,5,7,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step440653 : Forces 13 101 16 [1,9,4,0,5,7,11,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440654 : Forces 13 101 16 [1,9,4,15,5,7,11,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440655 : Forces 13 101 16 [1,9,4,0,5,7,11,15,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step440656 : Forces 13 101 16 [1,9,4,0,5,7,11,0,3,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step423299 : Forces 13 101 15 [1,9,4,0,5,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440655⟩, True.intro⟩, step440656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386105 : Forces 13 101 14 [1,9,4,0,5,7,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423299
  decide +kernel

theorem step316514 : Forces 13 101 13 [1,9,4,0,5,7,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step386105
  decide +kernel

theorem step222951 : Forces 13 101 12 [1,9,4,0,5,7,11,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step316514
  decide +kernel

theorem step222952 : Forces 13 101 12 [1,9,4,0,5,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222953 : Forces 13 101 12 [1,9,4,0,5,7,0,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144515 : Forces 13 101 11 [1,9,4,0,5,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222950⟩, True.intro⟩, True.intro⟩, step222951⟩, step222952⟩, True.intro⟩, step222953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83533 : Forces 13 101 10 [1,9,4,0,5,7,0,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144515
  decide +kernel

theorem step83534 : Forces 13 101 10 [1,0,4,9,5,7,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144516 : Forces 13 101 11 [1,0,4,0,5,7,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386106 : Forces 13 101 14 [1,10,4,0,5,7,9,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386107 : Forces 13 101 14 [1,10,4,13,5,7,9,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386108 : Forces 13 101 14 [1,10,4,0,5,7,9,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386109 : Forces 13 101 14 [1,10,4,0,5,7,9,0,3,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step316515 : Forces 13 101 13 [1,10,4,0,5,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step386106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386108⟩, True.intro⟩, step386109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222954 : Forces 13 101 12 [1,10,4,0,5,7,9,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step316515
  decide +kernel

theorem step144517 : Forces 13 101 11 [1,10,4,0,5,7,9,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step222954
  decide +kernel

theorem step144518 : Forces 13 101 11 [1,0,4,10,5,7,9,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144519 : Forces 13 101 11 [1,0,4,0,5,7,9,10,3,0,6,2] [] Required := by
  refine priced 10001 [(46,p 0xc98a48c520628e314618a29320831a3082),(91,p 0x326292314814a39320831a3082),(46,p 0x326292314814a39120831a3082),(867,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step144520 : Forces 13 101 11 [1,0,4,0,5,7,9,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step83535 : Forces 13 101 10 [1,0,4,0,5,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144517⟩, True.intro⟩, step144518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144519⟩, True.intro⟩, step144520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83536 : Forces 13 101 10 [1,0,4,0,5,7,0,9,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83537 : Forces 13 101 10 [1,0,4,0,5,7,0,0,3,9,6,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40130 : Forces 13 101 9 [1,0,4,0,5,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83533⟩, True.intro⟩, step83534⟩, True.intro⟩, True.intro⟩, step83535⟩, step83536⟩, True.intro⟩, step83537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18078 : Forces 13 101 8 [1,0,4,0,5,7,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40130
  decide +kernel

theorem step83538 : Forces 13 101 10 [1,0,4,0,5,0,7,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step222955 : Forces 13 101 12 [1,9,4,0,5,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222956 : Forces 13 101 12 [1,9,4,11,5,0,7,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316516 : Forces 13 101 13 [1,9,4,0,5,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316517 : Forces 13 101 13 [1,9,4,12,5,11,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step450148 : Forces 13 101 18 [1,9,4,0,5,11,7,12,3,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450149 : Forces 13 101 18 [1,9,4,17,5,11,7,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step450150 : Forces 13 101 18 [1,9,4,0,5,11,7,12,3,17,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step447947 : Forces 13 101 17 [1,9,4,0,5,11,7,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step450148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440657 : Forces 13 101 16 [1,9,4,0,5,11,7,12,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step447947
  decide +kernel

theorem step423300 : Forces 13 101 15 [1,9,4,0,5,11,7,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440657
  decide +kernel

theorem step386110 : Forces 13 101 14 [1,9,4,0,5,11,7,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423300
  decide +kernel

theorem step316518 : Forces 13 101 13 [1,9,4,0,5,11,7,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step386110
  decide +kernel

theorem step316519 : Forces 13 101 13 [1,9,4,0,5,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222957 : Forces 13 101 12 [1,9,4,0,5,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316518⟩, True.intro⟩, step316519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222958 : Forces 13 101 12 [1,9,4,0,5,0,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222959 : Forces 13 101 12 [1,9,4,0,5,0,7,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144521 : Forces 13 101 11 [1,9,4,0,5,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222956⟩, True.intro⟩, step222957⟩, True.intro⟩, step222958⟩, True.intro⟩, step222959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83539 : Forces 13 101 10 [1,9,4,0,5,0,7,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144521
  decide +kernel

theorem step83540 : Forces 13 101 10 [1,0,4,9,5,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step144522 : Forces 13 101 11 [1,0,4,0,5,9,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144523 : Forces 13 101 11 [1,10,4,0,5,9,7,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144524 : Forces 13 101 11 [1,0,4,10,5,9,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step144525 : Forces 13 101 11 [1,0,4,0,5,9,7,10,3,0,6,2] [] Required := by
  refine priced 10001 [(46,p 0xc98a48c520628e314618a29320831a3082),(91,p 0x326292314814a39320831a3082),(46,p 0x326292314814a39120831a3082),(867,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step144526 : Forces 13 101 11 [1,0,4,0,5,9,7,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step83541 : Forces 13 101 10 [1,0,4,0,5,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144523⟩, True.intro⟩, step144524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144525⟩, True.intro⟩, step144526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83542 : Forces 13 101 10 [1,0,4,0,5,0,7,9,3,0,6,2] [] Required := by
  refine priced 10001 [(185,p 0x19314918a40c51ca92628f1c83162882),(185,p 0x19314918a40c51ca92628f1883162882),(186,p 0x19314918a40a51c992628f1883162882),(370,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step83543 : Forces 13 101 10 [1,0,4,0,5,0,7,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40131 : Forces 13 101 9 [1,0,4,0,5,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83539⟩, True.intro⟩, step83540⟩, True.intro⟩, step83541⟩, True.intro⟩, step83542⟩, True.intro⟩, step83543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18079 : Forces 13 101 8 [1,0,4,0,5,0,7,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40131
  decide +kernel

theorem step18080 : Forces 13 101 8 [1,0,4,0,5,0,0,7,3,0,6,2] [] Required := by
  refine priced 10001 [(231,p 0x326292314832a92628d1883162882),(23,p 0x32629231482a992628d1883162882),(716,p 0x326292314826992628d1883162882),(23,p 0x32629231482678c628b1483162882),(116,p 0xa52841ce10840e1882),(796,p 0xa1082)] ?_
  decide +kernel

theorem step18081 : Forces 13 101 8 [1,0,4,0,5,0,0,0,3,7,6,2] [] Required := by
  refine priced 9998 [(105,p 0xcaa990628f1883162882),(489,p 0xca6990628f1483162882),(105,p 0xca678e628f1483162882),(175,p 0x9a278e628d14830e1882),(839,p 0x2689e318a14840e1882),(175,p 0x2279e318a14840a1082)] ?_
  decide +kernel

theorem step8332 : Forces 13 101 7 [1,0,4,0,5,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18076⟩, True.intro⟩, step18077⟩, True.intro⟩, step18078⟩, step18079⟩, step18080⟩, True.intro⟩, step18081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3193 : Forces 13 101 6 [1,0,4,0,5,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8326⟩, True.intro⟩, step8327⟩, True.intro⟩, step8328⟩, step8329⟩, step8330⟩, True.intro⟩, step8331⟩, step8332⟩, True.intro⟩
  decide +kernel

end Pure13L101
