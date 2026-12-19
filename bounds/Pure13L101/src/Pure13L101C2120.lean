import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9757 : Forces 13 101 7 [3,4,0,0,1,0,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step9758 : Forces 13 101 7 [3,4,6,0,1,0,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(185,p 0xcb262926554c931478c41862082902),(371,p 0xcb262926554c931468c41852082902),(370,p 0xcb262925533c731468a41852082902),(185,p 0x32c98a4934cf1cc5162906),(741,p 0x19294a2279a318a),(741,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step9759 : Forces 13 101 7 [3,4,0,6,1,0,0,0,5,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9760 : Forces 13 101 7 [3,4,0,0,1,6,0,0,5,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step48416 : Forces 13 101 9 [3,4,0,0,1,0,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48417 : Forces 13 101 9 [3,4,8,0,1,0,6,0,5,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x659314932520e4c931478c41852082902),(454,p 0x65931492a4a0e44831468a41852082902),(455,p 0x6592d4926420e3c73142908)] ?_
  decide +kernel

theorem step48418 : Forces 13 101 9 [3,4,0,8,1,0,6,0,5,0,0,2] [] Required := by
  refine priced 10003 [(118,p 0x659314932520e4c931441883c718838c2),(79,p 0x6593149324a0e4c8314398834518828c2),(630,p 0x6593149324a0e4c831439882c518828c2),(118,p 0x65931492e4a0e4c831439882c518828c2),(79,p 0x6593149264a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step48419 : Forces 13 101 9 [3,4,0,0,1,8,6,0,5,0,0,2] [] Required := by
  refine priced 10000 [(750,p 0x659314932520e250612828f34618828c2),(83,p 0x1964c524992838b1c318818c2),(334,p 0x6592d4912840b1c318818c2),(166,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step48420 : Forces 13 101 9 [3,4,0,0,1,0,6,8,5,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48421 : Forces 13 101 9 [3,4,0,0,1,0,6,0,5,8,0,2] [] Required := by
  refine priced 10000 [(417,p 0x64c5a862d264b41c992628f34518828c2),(208,p 0x64c5a862d254a41c890628f34518828c2),(208,p 0x64c5a862d254941c78e628d2c518828c2),(625,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98861 : Forces 13 101 10 [3,4,0,0,1,0,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252156 : Forces 13 101 12 [3,4,9,0,1,0,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252157 : Forces 13 101 12 [3,4,9,11,1,0,6,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252158 : Forces 13 101 12 [3,4,9,0,1,11,6,0,5,0,8,2] [] Required := by
  refine priced 10000 [(213,p 0xc98a499290712830941478e41862083102),(425,p 0xc98a499290712830941478c41852082902),(213,p 0xc98a497290712830941478c41852082902),(1702,p 0x5294)] ?_
  decide +kernel

theorem step252159 : Forces 13 101 12 [3,4,9,0,1,0,6,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step252160 : Forces 13 101 12 [3,4,9,0,1,0,6,0,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step164943 : Forces 13 101 11 [3,4,9,0,1,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step252156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252157⟩, True.intro⟩, step252158⟩, True.intro⟩, step252159⟩, True.intro⟩, step252160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98862 : Forces 13 101 10 [3,4,9,0,1,0,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step164943
  decide +kernel

theorem step98863 : Forces 13 101 10 [3,4,0,9,1,0,6,0,5,0,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98864 : Forces 13 101 10 [3,4,0,0,1,9,6,0,5,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98865 : Forces 13 101 10 [3,4,0,0,1,0,6,9,5,0,8,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step98866 : Forces 13 101 10 [3,4,0,0,1,0,6,0,5,9,8,2] [] Required := by
  refine priced 10001 [(625,p 0x64a41c890628f2c518828c2),(313,p 0x4c841c78e628d2c318818c2),(312,p 0x4c841c78e628d1c318818c2),(625,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48422 : Forces 13 101 9 [3,4,0,0,1,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step98861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98862⟩, step98863⟩, True.intro⟩, step98864⟩, True.intro⟩, step98865⟩, True.intro⟩, step98866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21192 : Forces 13 101 8 [3,4,0,0,1,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step48416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48417⟩, step48418⟩, True.intro⟩, step48419⟩, True.intro⟩, step48420⟩, True.intro⟩, step48421⟩, step48422⟩, True.intro⟩
  decide +kernel

theorem step9761 : Forces 13 101 7 [3,4,0,0,1,0,6,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step21192
  decide +kernel

theorem step9762 : Forces 13 101 7 [3,4,0,0,1,0,0,6,5,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832a92629334618830c2),(60,p 0xcb2629231482a992628f34618830c2),(758,p 0xcb2629231482a990628d2c518828c2),(90,p 0x65729492688c628b24418820c2),(163,p 0xc5ac78c63091c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9763 : Forces 13 101 7 [3,4,0,0,1,0,0,0,5,6,0,2] [] Required := by
  refine priced 200 [(2,p 0xc98b50c5a4cb2a94628f3c718838c2),(2,p 0xc98b50c5a4caa990628f34618828c2),(1,p 0xc98b50c5a4ca6990628f34618828c2),(5,p 0xc98b50c5a4ca6990628f2c518828c2),(3,p 0xc98b50c5a4ca6890628f2c518828c2),(2,p 0xc98b50c5a4ba678e628d2c518828c2),(4,p 0xc98b50c5a4aa678e628b2c318818c2),(9,p 0xc98b50c5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step98867 : Forces 13 101 10 [3,4,0,0,1,0,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step164944 : Forces 13 101 11 [3,4,9,0,1,0,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step164945 : Forces 13 101 11 [3,4,9,10,1,0,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step164946 : Forces 13 101 11 [3,4,9,0,1,10,0,0,5,0,6,2] [] Required := by
  refine priced 10004 [(732,p 0x19314932a92730939478c41862083102),(244,p 0x1931492678e73073942908),(731,p 0x294a2239ce),(488,p 0xa52839ce)] ?_
  decide +kernel

theorem step252161 : Forces 13 101 12 [3,4,9,0,1,0,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252162 : Forces 13 101 12 [3,4,9,11,1,0,10,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step431863 : Forces 13 101 15 [3,4,9,0,1,11,10,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431864 : Forces 13 101 15 [3,4,9,14,1,11,10,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444407 : Forces 13 101 16 [3,4,9,0,1,11,10,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444408 : Forces 13 101 16 [3,4,9,15,1,11,10,14,5,0,6,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step444409 : Forces 13 101 16 [3,4,9,0,1,11,10,14,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step431865 : Forces 13 101 15 [3,4,9,0,1,11,10,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step444407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431866 : Forces 13 101 15 [3,4,9,0,1,11,10,0,5,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403421 : Forces 13 101 14 [3,4,9,0,1,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step431863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431865⟩, True.intro⟩, step431866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348382 : Forces 13 101 13 [3,4,9,0,1,11,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step403421
  decide +kernel

theorem step252163 : Forces 13 101 12 [3,4,9,0,1,11,10,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step348382
  decide +kernel

theorem step252164 : Forces 13 101 12 [3,4,9,0,1,0,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step252165 : Forces 13 101 12 [3,4,9,0,1,0,10,0,5,11,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step164947 : Forces 13 101 11 [3,4,9,0,1,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step252161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252162⟩, True.intro⟩, step252163⟩, True.intro⟩, step252164⟩, True.intro⟩, step252165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164948 : Forces 13 101 11 [3,4,9,0,1,0,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step164949 : Forces 13 101 11 [3,4,9,0,1,0,0,0,5,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step98868 : Forces 13 101 10 [3,4,9,0,1,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164945⟩, True.intro⟩, step164946⟩, step164947⟩, step164948⟩, True.intro⟩, step164949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98869 : Forces 13 101 10 [3,4,0,9,1,0,0,0,5,0,6,2] [] Required := by
  refine priced 10004 [(122,p 0x3262926534c8314398834518828c2),(488,p 0x3262926534c831439882c518828c2),(366,p 0x32629265344831439882c518828c2),(122,p 0x3262925533c731439882c518828c2),(365,p 0xa52879a318a)] ?_
  decide +kernel

theorem step98870 : Forces 13 101 10 [3,4,0,0,1,9,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(127,p 0x32629265524e612728f34618828c2),(506,p 0x32629265324e612728f34618828c2),(126,p 0x32629265324e612728f34518828c2),(507,p 0x3262924d11ce60e728b1c318818c2),(253,p 0x739c18c6)] ?_
  decide +kernel

theorem step164950 : Forces 13 101 11 [3,4,0,0,1,0,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252166 : Forces 13 101 12 [3,4,10,0,1,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252167 : Forces 13 101 12 [3,4,10,11,1,0,9,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403422 : Forces 13 101 14 [3,4,10,0,1,11,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403423 : Forces 13 101 14 [3,4,10,13,1,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step403424 : Forces 13 101 14 [3,4,10,0,1,11,9,13,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step403425 : Forces 13 101 14 [3,4,10,0,1,11,9,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348383 : Forces 13 101 13 [3,4,10,0,1,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step403422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403424⟩, True.intro⟩, step403425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252168 : Forces 13 101 12 [3,4,10,0,1,11,9,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step348383
  decide +kernel

theorem step252169 : Forces 13 101 12 [3,4,10,0,1,0,9,11,5,0,6,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252170 : Forces 13 101 12 [3,4,10,0,1,0,9,0,5,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step164951 : Forces 13 101 11 [3,4,10,0,1,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step252166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252167⟩, True.intro⟩, step252168⟩, True.intro⟩, step252169⟩, True.intro⟩, step252170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164952 : Forces 13 101 11 [3,4,0,10,1,0,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x193149324a0e4c831439882c518828c2),(555,p 0x1931492e4a0e44831439882c518828c2),(278,p 0x294a1a318a),(278,p 0x5294)] ?_
  decide +kernel

theorem step348384 : Forces 13 101 13 [3,4,0,0,1,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step348385 : Forces 13 101 13 [3,4,12,0,1,10,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step348386 : Forces 13 101 13 [3,4,0,12,1,10,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(645,p 0x64c524c9483894184a0a34618828c2),(323,p 0x64c524a928388418420a2c518828c2),(1290,p 0x5294)] ?_
  decide +kernel

theorem step348387 : Forces 13 101 13 [3,4,0,0,1,10,9,12,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step348388 : Forces 13 101 13 [3,4,0,0,1,10,9,0,5,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step252171 : Forces 13 101 12 [3,4,0,0,1,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step348384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348385⟩, step348386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348387⟩, True.intro⟩, step348388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164953 : Forces 13 101 11 [3,4,0,0,1,10,9,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step252171
  decide +kernel

theorem step164954 : Forces 13 101 11 [3,4,0,0,1,0,9,10,5,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164955 : Forces 13 101 11 [3,4,0,0,1,0,9,0,5,10,6,2] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98871 : Forces 13 101 10 [3,4,0,0,1,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164951⟩, step164952⟩, True.intro⟩, step164953⟩, True.intro⟩, step164954⟩, True.intro⟩, step164955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98872 : Forces 13 101 10 [3,4,0,0,1,0,0,9,5,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step98873 : Forces 13 101 10 [3,4,0,0,1,0,0,0,5,9,6,2] [] Required := by
  refine priced 10001 [(625,p 0xcaa890628f2c518828c2),(313,p 0x9a278e628d2c318818c2),(312,p 0x9a278e628d1c318818c2),(625,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48423 : Forces 13 101 9 [3,4,0,0,1,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step98867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98868⟩, step98869⟩, True.intro⟩, step98870⟩, step98871⟩, step98872⟩, True.intro⟩, step98873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21193 : Forces 13 101 8 [3,4,0,0,1,0,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48423
  decide +kernel

theorem step9764 : Forces 13 101 7 [3,4,0,0,1,0,0,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21193
  decide +kernel

theorem step3826 : Forces 13 101 6 [3,4,0,0,1,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step9757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9758⟩, step9759⟩, True.intro⟩, step9760⟩, step9761⟩, step9762⟩, True.intro⟩, step9763⟩, step9764⟩, True.intro⟩
  decide +kernel

theorem step9765 : Forces 13 101 7 [3,4,0,0,1,0,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step9766 : Forces 13 101 7 [3,4,6,0,1,0,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(323,p 0xc98b51965544831468a41852082902),(645,p 0xc98b51955344831468a41852082902),(645,p 0xc98b5154d13c73142908),(322,p 0x64b5a89a279a318a)] ?_
  decide +kernel

theorem step9767 : Forces 13 101 7 [3,4,0,6,1,0,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9768 : Forces 13 101 7 [3,4,0,0,1,6,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9769 : Forces 13 101 7 [3,4,0,0,1,0,6,0,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b51964a41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step9770 : Forces 13 101 7 [3,4,0,0,1,0,0,6,0,5,0,2] [] Required := by
  refine priced 9998 [(769,p 0xc98b51931282a890628f34518828c2),(769,p 0xc98b51525282278e628b1c318818c2),(770,p 0x5ad6)] ?_
  decide +kernel

theorem step9771 : Forces 13 101 7 [3,4,0,0,1,0,0,0,6,5,0,2] [] Required := by
  refine priced 200 [(2,p 0xc98b50c5a4cb2a94628f3c718838c2),(2,p 0xc98b50c5a4caa990628f34618828c2),(1,p 0xc98b50c5a4ca6990628f34618828c2),(5,p 0xc98b50c5a4ca6990628f2c518828c2),(3,p 0xc98b50c5a4ca6890628f2c518828c2),(2,p 0xc98b50c5a4ba678e628d2c518828c2),(4,p 0xc98b50c5a4aa678e628b2c318818c2),(9,p 0xc98b50c5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step9772 : Forces 13 101 7 [3,4,0,0,1,0,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(714,p 0x32caa890628f2c518828c2),(715,p 0x2a8a278e628b1c318818c2),(714,p 0x1544f34631458e18c4),(714,p 0x4210)] ?_
  decide +kernel

theorem step3827 : Forces 13 101 6 [3,4,0,0,1,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step9765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9766⟩, step9767⟩, True.intro⟩, step9768⟩, step9769⟩, step9770⟩, step9771⟩, True.intro⟩, step9772⟩, True.intro⟩
  decide +kernel

theorem step3828 : Forces 13 101 6 [3,4,0,0,1,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step3829 : Forces 13 101 6 [3,0,4,0,1,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step3830 : Forces 13 101 6 [3,5,4,0,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1965955344831468a41852082902),(1,p 0xcaa9a279a318a),(1,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step3831 : Forces 13 101 6 [3,0,4,5,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

theorem step3832 : Forces 13 101 6 [3,0,4,0,1,5,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(667,p 0x1965965524e612728f1c831a3082),(166,p 0x1965955120e610728b14830e1882),(167,p 0x196554d11ce60e1882),(500,p 0x6594d11ce70e1882)] ?_
  decide +kernel

theorem step3833 : Forces 13 101 6 [3,0,4,0,1,0,5,0,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step3834 : Forces 13 101 6 [3,0,4,0,1,0,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(208,p 0x1965931282a992628f1883162882),(70,p 0x1965931282a890628d1883162882),(278,p 0x19659312826890628d1883162882),(347,p 0x196592d2826890628d1483162882),(278,p 0x19655252826890628b14830e1882),(416,p 0xcae4a5244d18c50e1882)] ?_
  decide +kernel

theorem step3835 : Forces 13 101 6 [3,0,4,0,1,0,0,0,5,0,0,2] [] Required := by
  refine priced 9999 [(238,p 0x1964c524cae992628f1c831a3082),(286,p 0x1964c524caa992628d1883162882),(95,p 0x1964c524ba6990628d1883162882),(571,p 0x1964c5249a678e628b1483121882),(334,p 0xc94a5113cd18c50e1882),(95,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step3836 : Forces 13 101 6 [3,0,4,0,1,0,0,0,0,5,0,2] [] Required := by
  refine priced 10003 [(102,p 0x19316a32caa890628f18831a2882),(101,p 0x19316a32caa890628d18831a2882),(102,p 0x19316a32caa890628d1883162882),(284,p 0x19316a32caa890628d1483162882),(102,p 0x19316a32ca6890628d1483162882),(102,p 0x19316a32ba6890628d1483162882),(152,p 0x19316a329a2890628b14830e1882),(41,p 0x19316a2a9a2890628b14830e1882),(152,p 0x19316a2a9a278e628b14830e1882),(437,p 0x64c5a8aa289e398a14840e1882),(82,p 0x3262d45513cf1cc50e1882)] ?_
  decide +kernel

theorem step9773 : Forces 13 101 7 [3,0,4,0,1,0,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9774 : Forces 13 101 7 [3,6,4,0,1,0,0,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step9775 : Forces 13 101 7 [3,0,4,6,1,0,0,0,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9776 : Forces 13 101 7 [3,0,4,0,1,6,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step48424 : Forces 13 101 9 [3,0,4,0,1,0,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step98874 : Forces 13 101 10 [3,8,4,0,1,0,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98875 : Forces 13 101 10 [3,8,4,9,1,0,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step98876 : Forces 13 101 10 [3,8,4,0,1,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step98877 : Forces 13 101 10 [3,8,4,0,1,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step98878 : Forces 13 101 10 [3,8,4,0,1,0,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(476,p 0x193149325a0e4c931478e41862082902),(953,p 0x64b524992838f1cc5162906)] ?_
  decide +kernel

theorem step98879 : Forces 13 101 10 [3,8,4,0,1,0,6,0,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x32990838f1cc5162906),(1,p 0x2a990838f1cc5162906)] ?_
  decide +kernel

theorem step48425 : Forces 13 101 9 [3,8,4,0,1,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98875⟩, True.intro⟩, step98876⟩, True.intro⟩, step98877⟩, step98878⟩, step98879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48426 : Forces 13 101 9 [3,0,4,8,1,0,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48427 : Forces 13 101 9 [3,0,4,0,1,8,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(510,p 0x32cb2520e250612828f1c831a3082),(204,p 0x19653210710830b14830e1882),(204,p 0xcb2990838910830e1882),(817,p 0xca6990838910830e1882)] ?_
  decide +kernel

theorem step48428 : Forces 13 101 9 [3,0,4,0,1,0,6,8,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32c98940c49c992628f1c83162882),(2,p 0x195494a078e628b14830e1882)] ?_
  decide +kernel

theorem step48429 : Forces 13 101 9 [3,0,4,0,1,0,6,0,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48430 : Forces 13 101 9 [3,0,4,0,1,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step21194 : Forces 13 101 8 [3,0,4,0,1,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48425⟩, True.intro⟩, step48426⟩, True.intro⟩, step48427⟩, True.intro⟩, step48428⟩, step48429⟩, step48430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9777 : Forces 13 101 7 [3,0,4,0,1,0,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21194
  decide +kernel

theorem step48431 : Forces 13 101 9 [3,0,4,0,1,0,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step98880 : Forces 13 101 10 [3,8,4,0,1,0,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98881 : Forces 13 101 10 [3,8,4,9,1,0,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step98882 : Forces 13 101 10 [3,8,4,0,1,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x1964c4a0992730939478c41862083102),(588,p 0x1964b4a0990730839468c41852082902),(392,p 0x65325282239cc1ce5162906),(2353,p 0x5494a439ce)] ?_
  decide +kernel

theorem step98883 : Forces 13 101 10 [3,8,4,0,1,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step98884 : Forces 13 101 10 [3,8,4,0,1,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step98885 : Forces 13 101 10 [3,8,4,0,1,0,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc98941544831468c41852082902),(527,p 0xc94941344831468a41852082902),(1052,p 0x94a489a318a)] ?_
  decide +kernel

theorem step48432 : Forces 13 101 9 [3,8,4,0,1,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step98880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98881⟩, True.intro⟩, step98882⟩, step98883⟩, True.intro⟩, step98884⟩, step98885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48433 : Forces 13 101 9 [3,0,4,8,1,0,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48434 : Forces 13 101 9 [3,0,4,0,1,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98941524e612728f18831a2882),(161,p 0x32c98941524e612728d1883162882),(322,p 0x32c98941320e610728d1883162882),(646,p 0xca64a5044739839ca14840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step98886 : Forces 13 101 10 [3,0,4,0,1,0,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step164956 : Forces 13 101 11 [3,9,4,0,1,0,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step164957 : Forces 13 101 11 [3,9,4,10,1,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step164958 : Forces 13 101 11 [3,9,4,0,1,10,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0xcb26250292712930949478c41862083102),(1177,p 0x194c94a02908),(588,p 0x2a4a52)] ?_
  decide +kernel

theorem step164959 : Forces 13 101 11 [3,9,4,0,1,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step164960 : Forces 13 101 11 [3,9,4,0,1,0,8,6,0,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0x64c4a0524e44831468c41852082902),(1111,p 0xa92940f1cc5162906),(555,p 0x1325281a318a)] ?_
  decide +kernel

theorem step98887 : Forces 13 101 10 [3,9,4,0,1,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step164956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164957⟩, True.intro⟩, step164958⟩, True.intro⟩, True.intro⟩, step164959⟩, step164960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98888 : Forces 13 101 10 [3,0,4,9,1,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 5 6 8 14 ?_
  decide +kernel

theorem step98889 : Forces 13 101 10 [3,0,4,0,1,9,8,6,0,0,5,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98890 : Forces 13 101 10 [3,0,4,0,1,0,8,6,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98891 : Forces 13 101 10 [3,0,4,0,1,0,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step48435 : Forces 13 101 9 [3,0,4,0,1,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step98886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98887⟩, True.intro⟩, step98888⟩, True.intro⟩, step98889⟩, True.intro⟩, True.intro⟩, step98890⟩, step98891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48436 : Forces 13 101 9 [3,0,4,0,1,0,0,6,8,0,5,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48437 : Forces 13 101 9 [3,0,4,0,1,0,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step21195 : Forces 13 101 8 [3,0,4,0,1,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step48431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48432⟩, True.intro⟩, step48433⟩, True.intro⟩, step48434⟩, step48435⟩, True.intro⟩, step48436⟩, step48437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9778 : Forces 13 101 7 [3,0,4,0,1,0,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21195
  decide +kernel

theorem step9779 : Forces 13 101 7 [3,0,4,0,1,0,0,0,6,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x64c524caa992628f18831a3082),(312,p 0x64c524caa992628f1883162882),(625,p 0x64c5249a678e628b14830e1882),(1875,p 0x1084)] ?_
  decide +kernel

theorem step9780 : Forces 13 101 7 [3,0,4,0,1,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(291,p 0x32caa890628d1883162882),(290,p 0x32ca6890628d1483162882),(291,p 0x32aa6890628d14830e1882),(349,p 0x329a278e628b14830e1882),(407,p 0x268a278e628b14830e1882),(291,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step3837 : Forces 13 101 6 [3,0,4,0,1,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9774⟩, True.intro⟩, step9775⟩, True.intro⟩, step9776⟩, step9777⟩, step9778⟩, step9779⟩, step9780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1294 : Forces 13 101 5 [3,0,4,0,1,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3830⟩, True.intro⟩, step3831⟩, True.intro⟩, step3832⟩, step3833⟩, step3834⟩, step3835⟩, step3836⟩, step3837⟩, True.intro⟩
  decide +kernel

theorem step1295 : Forces 13 101 5 [3,0,0,4,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(329,p 0x32cb2caa89062883106962882),(66,p 0x32cb2ca689062883105962882),(263,p 0x32cb2ca689062873105962882),(66,p 0x32cb2aa689062873105962882),(197,p 0x32cb2aa688e62873105962882),(197,p 0x32cb29a688e62873105922082),(724,p 0x1955344f18c60a1082)] ?_
  decide +kernel

theorem step1296 : Forces 13 101 5 [3,0,0,0,1,4,0,0,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x32cb2ca649cc24e51e69a3082),(1,p 0x32cb29a241cc1ce51a48e1882),(1,p 0x32caa9a241cc1ce51a38e1882),(1,p 0x6554c842038a1082)] ?_
  decide +kernel

end Pure13L101
