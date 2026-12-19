import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3874 : Forces 13 101 6 [0,3,0,0,1,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e58a310b),(1,p 0x196534d11cc51a4883109),(1,p 0x194d344f18c5163863107),(6,p 0x3)] ?_
  decide +kernel

theorem step21255 : Forces 13 101 8 [5,3,0,0,1,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21256 : Forces 13 101 8 [5,3,7,0,1,0,0,0,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6595d344831468a41852082902),(1,p 0x2a9a279a318a)] ?_
  decide +kernel

theorem step21257 : Forces 13 101 8 [5,3,0,7,1,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 8 ?_
  decide +kernel

theorem step21258 : Forces 13 101 8 [5,3,0,0,1,7,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step99080 : Forces 13 101 10 [5,3,0,0,1,0,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step165202 : Forces 13 101 11 [5,3,9,0,1,0,7,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step165203 : Forces 13 101 11 [5,3,9,10,1,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step165204 : Forces 13 101 11 [5,3,9,0,1,10,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step165205 : Forces 13 101 11 [5,3,9,0,1,0,7,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step252403 : Forces 13 101 12 [5,3,9,0,1,0,7,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252404 : Forces 13 101 12 [5,3,9,11,1,0,7,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252405 : Forces 13 101 12 [5,3,9,0,1,11,7,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403578 : Forces 13 101 14 [5,3,9,0,1,0,7,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403579 : Forces 13 101 14 [5,3,9,13,1,0,7,11,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step403580 : Forces 13 101 14 [5,3,9,0,1,13,7,11,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step403581 : Forces 13 101 14 [5,3,9,0,1,0,7,11,10,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step348539 : Forces 13 101 13 [5,3,9,0,1,0,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step403578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403579⟩, True.intro⟩, step403580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252406 : Forces 13 101 12 [5,3,9,0,1,0,7,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348539
  decide +kernel

theorem step252407 : Forces 13 101 12 [5,3,9,0,1,0,7,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165206 : Forces 13 101 11 [5,3,9,0,1,0,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step252403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252404⟩, True.intro⟩, step252405⟩, True.intro⟩, step252406⟩, True.intro⟩, step252407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165207 : Forces 13 101 11 [5,3,9,0,1,0,7,0,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x32990838f1cc5162906),(1,p 0xaa6420e3463142908),(2,p 0x9a2420e3463142908)] ?_
  decide +kernel

theorem step99081 : Forces 13 101 10 [5,3,9,0,1,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step165202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165203⟩, True.intro⟩, step165204⟩, True.intro⟩, step165205⟩, step165206⟩, step165207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99082 : Forces 13 101 10 [5,3,0,9,1,0,7,0,0,0,4,2] [] Required := by
  refine priced 10002 [(149,p 0x32cb2620e4c931441883c618830c2),(150,p 0x32cb2520e44831439882c518828c2),(746,p 0x32cae4a0e44831439882c518828c2),(298,p 0x5d321081a318a),(150,p 0x2a4a52)] ?_
  decide +kernel

theorem step99083 : Forces 13 101 10 [5,3,0,0,1,9,7,0,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x32cb2520e25061282913c618830c2),(2,p 0xca6990838b1c318818c2),(3,p 0x65344841c58e18c4),(6,p 0x4a52)] ?_
  decide +kernel

theorem step165208 : Forces 13 101 11 [5,3,0,0,1,0,7,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252408 : Forces 13 101 12 [5,3,10,0,1,0,7,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252409 : Forces 13 101 12 [5,3,10,11,1,0,7,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252410 : Forces 13 101 12 [5,3,10,0,1,11,7,9,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step252411 : Forces 13 101 12 [5,3,10,0,1,0,7,9,11,0,4,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252412 : Forces 13 101 12 [5,3,10,0,1,0,7,9,0,11,4,2] [] Required := by
  refine priced 10000 [(455,p 0x64b4a0524e44831468a41852082902),(454,p 0x64a4a04a4e44831468a41852082902),(909,p 0x2a4a503c73142908)] ?_
  decide +kernel

theorem step165209 : Forces 13 101 11 [5,3,10,0,1,0,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step252408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252409⟩, True.intro⟩, step252410⟩, True.intro⟩, True.intro⟩, step252411⟩, step252412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165210 : Forces 13 101 11 [5,3,0,10,1,0,7,9,0,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a05a4e4c9314418834518828c2),(790,p 0x1964b4a04a4e44831439882c518828c2),(263,p 0x324a5234631418c6)] ?_
  decide +kernel

theorem step165211 : Forces 13 101 11 [5,3,0,0,1,10,7,9,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0xcb26250252712930f2c518828c2),(834,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step165212 : Forces 13 101 11 [5,3,0,0,1,0,7,9,10,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165213 : Forces 13 101 11 [5,3,0,0,1,0,7,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step99084 : Forces 13 101 10 [5,3,0,0,1,0,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step165208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165209⟩, step165210⟩, True.intro⟩, step165211⟩, True.intro⟩, True.intro⟩, step165212⟩, step165213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165214 : Forces 13 101 11 [5,3,0,0,1,0,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252413 : Forces 13 101 12 [5,3,10,0,1,0,7,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252414 : Forces 13 101 12 [5,3,10,11,1,0,7,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252415 : Forces 13 101 12 [5,3,10,0,1,11,7,0,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step252416 : Forces 13 101 12 [5,3,10,0,1,0,7,11,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step252417 : Forces 13 101 12 [5,3,10,0,1,0,7,0,9,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x1325071e398a2c520c2904),(1,p 0x26420e3c73142908),(1,p 0x4210)] ?_
  decide +kernel

theorem step165215 : Forces 13 101 11 [5,3,10,0,1,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step252413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252414⟩, True.intro⟩, step252415⟩, True.intro⟩, step252416⟩, True.intro⟩, step252417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165216 : Forces 13 101 11 [5,3,0,10,1,0,7,0,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x193149324a0e448314398834518828c2),(527,p 0x193149324a0e44831439882c518828c2),(526,p 0x529421081a318a)] ?_
  decide +kernel

theorem step165217 : Forces 13 101 11 [5,3,0,0,1,10,7,0,9,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0x19314932620e25061282913c718838c2),(67,p 0x193149264a0e210610828f34518828c2),(267,p 0x193149264a0e210610828f2c318818c2),(1000,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step165218 : Forces 13 101 11 [5,3,0,0,1,0,7,10,9,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165219 : Forces 13 101 11 [5,3,0,0,1,0,7,0,9,10,4,2] [] Required := by
  refine priced 10001 [(556,p 0x64a41c890628f2c518828c2),(277,p 0x54941c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step99085 : Forces 13 101 10 [5,3,0,0,1,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165215⟩, step165216⟩, True.intro⟩, step165217⟩, True.intro⟩, step165218⟩, True.intro⟩, step165219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99086 : Forces 13 101 10 [5,3,0,0,1,0,7,0,0,9,4,2] [] Required := by
  refine priced 10000 [(278,p 0x1964b41c890628f2c518828c2),(555,p 0x195c941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48545 : Forces 13 101 9 [5,3,0,0,1,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step99080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99081⟩, step99082⟩, True.intro⟩, step99083⟩, True.intro⟩, step99084⟩, step99085⟩, step99086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21259 : Forces 13 101 8 [5,3,0,0,1,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48545
  decide +kernel

theorem step21260 : Forces 13 101 8 [5,3,0,0,1,0,0,7,0,0,4,2] [] Required := by
  refine priced 10002 [(286,p 0x65931282a992628f34618828c2),(285,p 0x65931282a890628f2c518828c2),(286,p 0x659312826890628d2c518828c2),(572,p 0x65325282278e628b1c318818c2)] ?_
  decide +kernel

theorem step21261 : Forces 13 101 8 [5,3,0,0,1,0,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(133,p 0x64c524cae992628f34618828c2),(400,p 0x64c524caa992628f34618828c2),(134,p 0x64c524caa992628f34518828c2),(266,p 0x64c5249a678e628b2c518818c2),(267,p 0x64c5249a278e628b1c318818c2),(133,p 0x739c18c6)] ?_
  decide +kernel

theorem step21262 : Forces 13 101 8 [5,3,0,0,1,0,0,0,0,7,4,2] [] Required := by
  refine priced 20 [(1,p 0x32caa890628f2c518828c2),(1,p 0x329a278e628b1c318818c2),(1,p 0x2a8a268c628b1c318818c2),(2,p 0x1345134631458e18c4),(1,p 0x4d13cd18c51618c6)] ?_
  decide +kernel

theorem step9841 : Forces 13 101 7 [5,3,0,0,1,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21256⟩, step21257⟩, True.intro⟩, step21258⟩, step21259⟩, step21260⟩, step21261⟩, step21262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3875 : Forces 13 101 6 [5,3,0,0,1,0,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9841
  decide +kernel

theorem step3876 : Forces 13 101 6 [0,3,5,0,1,0,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2caa992628f18830a410b),(294,p 0xcb2ba6890628f14830a410b),(294,p 0xcb2ba6890628d14830a410b),(589,p 0x1955344f1cc50a4207),(3823,p 0x3)] ?_
  decide +kernel

theorem step3877 : Forces 13 101 6 [0,3,0,5,1,0,0,0,0,0,4,2] [] Required := by
  refine collision 3 5 10 12 6 ?_
  decide +kernel

theorem step3878 : Forces 13 101 6 [0,3,0,0,1,5,0,0,0,0,4,2] [] Required := by
  refine collision 4 6 10 12 6 ?_
  decide +kernel

theorem step3879 : Forces 13 101 6 [0,3,0,0,1,0,5,0,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xcb2c98839324c51e58a310b),(2,p 0xcb2a92839120c51e58a310b),(1,p 0xcb2992839120c51658a3107),(1,p 0xcaa992838f1cc5163863107),(1,p 0xcaa890838f1cc5163863107),(1,p 0x5),(14,p 0x3)] ?_
  decide +kernel

theorem step3880 : Forces 13 101 6 [0,3,0,0,1,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504d320c51e58a310b),(834,p 0xca64a5044f18c5163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step3881 : Forces 13 101 6 [0,3,0,0,1,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e68c310d),(123,p 0xc98a4994d324c51e68c310d),(247,p 0xc98a4994d324c51e68a310b),(618,p 0xc98a4934cf1cc5165863107),(4197,p 0x3)] ?_
  decide +kernel

theorem step3882 : Forces 13 101 6 [0,3,0,0,1,0,0,0,0,5,4,2] [] Required := by
  refine priced 10002 [(75,p 0x65955320c51e68a310b),(298,p 0x65955320c51e58a310b),(75,p 0x6594d320c51e58a310b),(74,p 0x6594d120c51e58a310b),(299,p 0x6594d120c51a58a310b),(75,p 0x65545120c51a58a3107),(149,p 0x55344f1cc51a3863107),(373,p 0x55144f1cc5163863107),(149,p 0x4d13cf18c5163863107),(75,p 0xe7385),(3358,p 0x3)] ?_
  decide +kernel

theorem step1311 : Forces 13 101 5 [0,3,0,0,1,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3875⟩, True.intro⟩, step3876⟩, step3877⟩, True.intro⟩, step3878⟩, step3879⟩, step3880⟩, step3881⟩, step3882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327 : Forces 13 101 4 [0,0,3,0,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(88,p 0x6596595d324c51e390634d),(175,p 0x6596595d324c51a31062cb),(88,p 0x65965955324c51a31062cb),(175,p 0x65965955320c51a31062cb),(88,p 0x6596554d120c51a31062cb),(877,p 0x65955344f1cc51629061c7),(351,p 0x32aa689e318c1c7),(790,p 0x16b583)] ?_
  decide +kernel

theorem step328 : Forces 13 101 4 [0,0,0,3,1,0,0,0,0,0,0,2] [] Required := by
  refine priced 100 [(1,p 0x6596594d320c510620f3cb),(8,p 0x6596594d320c50e620b2cb),(1,p 0x6596534d120c50e620b2cb),(1,p 0x6596514511cc50c6209249),(46,p 0x3)] ?_
  decide +kernel

theorem step329 : Forces 13 101 4 [0,0,0,0,1,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(22,p 0x65965964c39861ca4d13cf),(53,p 0x6596595ca39851ca44f3cf),(455,p 0x6596594c939849ca3cd34d),(553,p 0x65965544839841ca34b1c7),(209,p 0x1965544f1ce60e72871c7),(112,p 0x64a5284210145),(597,p 0x62d6143),(3638,p 0x3)] ?_
  decide +kernel

theorem step330 : Forces 13 101 4 [0,0,0,0,1,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x659659310726498a3cf2cb),(357,p 0x659655290722418a3cb2cb),(357,p 0x65955325071e398a2cb1c7),(358,p 0x65955121071e398a2c71c7),(1428,p 0x5ad6143)] ?_
  decide +kernel

theorem step331 : Forces 13 101 4 [0,0,0,0,1,0,0,3,0,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0x65964c4a0ca6498a44d34b),(126,p 0x65964c4a0ca6498a44d2cb),(127,p 0x65964c4a0aa6498a44d2cb),(379,p 0x65964c4a09a2418a34d2cb),(760,p 0x6594c94a089e318a2c71c7),(190,p 0x62d6143)] ?_
  decide +kernel

theorem step332 : Forces 13 101 4 [0,0,0,0,1,0,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(247,p 0x659314932ca6498a3cd34d),(123,p 0x6593149329a6498a3cd34d),(247,p 0x6593149329a6498a3cd2cb),(618,p 0x65931492699e398a2cb1c7),(4197,p 0x3)] ?_
  decide +kernel

theorem step333 : Forces 13 101 4 [0,0,0,0,1,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a8cb2aa6418a3cd2cb),(298,p 0x64c5a8cb2aa6418a3cb2cb),(75,p 0x64c5a8cb29a6418a3cb2cb),(74,p 0x64c5a8cb29a2418a3cb2cb),(299,p 0x64c5a8cb29a2418a34b2cb),(75,p 0x64c5a8caa8a2418a34b2c7),(149,p 0x64c5a8aa689e398a3471c7),(373,p 0x64c5a8aa289e398a2c71c7),(149,p 0x64c5a89a279e318a2c71c7),(75,p 0x64c5a839ce145),(149,p 0x143),(3209,p 0x3)] ?_
  decide +kernel

theorem step1312 : Forces 13 101 5 [0,0,0,0,1,0,0,0,0,0,3,2] [4] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a3cb2cb),(1,p 0x32ca69a2398a349249),(1,p 0x329a689e318a2c71c7),(6,p 0x3)] ?_
  decide +kernel

theorem step9842 : Forces 13 101 7 [4,0,0,0,1,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
