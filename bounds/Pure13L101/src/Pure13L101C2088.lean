import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9405 : Forces 13 101 7 [2,0,1,0,0,0,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step9406 : Forces 13 101 7 [2,6,1,0,0,0,0,0,5,0,4,3] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9407 : Forces 13 101 7 [2,0,1,6,0,0,0,0,5,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step47974 : Forces 13 101 9 [2,0,1,0,6,0,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step47975 : Forces 13 101 9 [2,8,1,0,6,0,0,0,5,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x3262926554c831468c41852082902),(278,p 0x3262924d13c731458a41842082102),(1389,p 0x1e318c)] ?_
  decide +kernel

theorem step47976 : Forces 13 101 9 [2,0,1,8,6,0,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step98213 : Forces 13 101 10 [2,0,1,0,6,8,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step98214 : Forces 13 101 10 [2,9,1,0,6,8,0,0,5,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492a990730739468a41852082902),(1,p 0x529444739c2108),(2,p 0x294a2239ce),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step98215 : Forces 13 101 10 [2,0,1,9,6,8,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step98216 : Forces 13 101 10 [2,0,1,0,6,8,9,0,5,0,4,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e250612828f1c831a3082),(555,p 0x64c524992838b14830e1882),(556,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98217 : Forces 13 101 10 [2,0,1,0,6,8,0,9,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step98218 : Forces 13 101 10 [2,0,1,0,6,8,0,0,5,9,4,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step47977 : Forces 13 101 9 [2,0,1,0,6,8,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step98213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98214⟩, True.intro⟩, step98215⟩, True.intro⟩, True.intro⟩, step98216⟩, step98217⟩, True.intro⟩, step98218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98219 : Forces 13 101 10 [2,0,1,0,6,0,8,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step98220 : Forces 13 101 10 [2,9,1,0,6,0,8,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e3c731458a41852082102),(556,p 0x64c524992838f1cc5162906),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step98221 : Forces 13 101 10 [2,0,1,9,6,0,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98222 : Forces 13 101 10 [2,0,1,0,6,9,8,0,5,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x193149325a0e250612828f1c831a3082),(3,p 0x64c524992838b14830e1882),(2,p 0x21080e1882)] ?_
  decide +kernel

theorem step98223 : Forces 13 101 10 [2,0,1,0,6,0,8,9,5,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40b51c992628f1883162882),(1,p 0xc98a48c520990628d1483162882)] ?_
  decide +kernel

theorem step98224 : Forces 13 101 10 [2,0,1,0,6,0,8,0,5,9,4,3] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step47978 : Forces 13 101 9 [2,0,1,0,6,0,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step98219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98220⟩, True.intro⟩, step98221⟩, True.intro⟩, step98222⟩, True.intro⟩, step98223⟩, True.intro⟩, step98224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47979 : Forces 13 101 9 [2,0,1,0,6,0,0,8,5,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a990628d1883162882)] ?_
  decide +kernel

theorem step47980 : Forces 13 101 9 [2,0,1,0,6,0,0,0,5,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step20931 : Forces 13 101 8 [2,0,1,0,6,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step47974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47975⟩, True.intro⟩, step47976⟩, True.intro⟩, step47977⟩, step47978⟩, step47979⟩, True.intro⟩, step47980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9408 : Forces 13 101 7 [2,0,1,0,6,0,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20931
  decide +kernel

theorem step47981 : Forces 13 101 9 [2,0,1,0,0,6,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step47982 : Forces 13 101 9 [2,8,1,0,0,6,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(278,p 0x3262925d320e61e68c41852082902),(278,p 0x3262924d11ce61e58a41842082102),(1666,p 0xb94a4933c73986922106),(1111,p 0x14a5133c73985922106),(1667,p 0x44739c294a)] ?_
  decide +kernel

theorem step47983 : Forces 13 101 9 [2,0,1,8,0,6,0,0,5,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x32629265324e61e314818a31a2882),(666,p 0x19314926990730f18a4122082)] ?_
  decide +kernel

theorem step98225 : Forces 13 101 10 [2,0,1,0,8,6,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step98226 : Forces 13 101 10 [2,9,1,0,8,6,0,0,5,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x19314932992730839468c41852082902),(527,p 0x19314926990730739468c41852082102),(2105,p 0x294a2239ce),(526,p 0x39ce)] ?_
  decide +kernel

theorem step98227 : Forces 13 101 10 [2,0,1,9,8,6,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step164234 : Forces 13 101 11 [2,0,1,0,8,6,9,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step164235 : Forces 13 101 11 [2,10,1,0,8,6,9,0,5,0,4,3] [] Required := by
  refine priced 9999 [(333,p 0xc98a499290712830941478e41862083102),(667,p 0x64c524992838841868c41842082102),(2667,p 0xa5284210)] ?_
  decide +kernel

theorem step164236 : Forces 13 101 11 [2,0,1,10,8,6,9,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step164237 : Forces 13 101 11 [2,0,1,0,8,6,9,10,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step164238 : Forces 13 101 11 [2,0,1,0,8,6,9,0,5,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step98228 : Forces 13 101 10 [2,0,1,0,8,6,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step164234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step164235⟩, True.intro⟩, step164236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164237⟩, True.intro⟩, step164238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98229 : Forces 13 101 10 [2,0,1,0,8,6,0,9,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step98230 : Forces 13 101 10 [2,0,1,0,8,6,0,0,5,9,4,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step47984 : Forces 13 101 9 [2,0,1,0,8,6,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step98225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98226⟩, True.intro⟩, step98227⟩, True.intro⟩, True.intro⟩, step98228⟩, step98229⟩, True.intro⟩, step98230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47985 : Forces 13 101 9 [2,0,1,0,0,6,8,0,5,0,4,3] [] Required := by
  refine priced 10002 [(694,p 0x32629254941c4a0c44d1883122082),(278,p 0x3262924c941c4a0c3cb1483122082),(417,p 0x3262924c941c420c3cb1483122082),(139,p 0x192d4926420e3c910830e1882),(278,p 0xa528421018a50e1882)] ?_
  decide +kernel

theorem step47986 : Forces 13 101 9 [2,0,1,0,0,6,0,8,5,0,4,3] [] Required := by
  refine priced 10001 [(167,p 0x32629231482649cc4cd1883162882),(500,p 0x32629231482649cc4cd1883162082),(166,p 0x32629231482649cc3cd1883162082),(334,p 0x32629229482649cc3cb1483122082),(166,p 0x294a2239cc2c910830e1882)] ?_
  decide +kernel

theorem step47987 : Forces 13 101 9 [2,0,1,0,0,6,0,0,5,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step20932 : Forces 13 101 8 [2,0,1,0,0,6,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step47981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47982⟩, True.intro⟩, step47983⟩, step47984⟩, True.intro⟩, step47985⟩, step47986⟩, True.intro⟩, step47987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9409 : Forces 13 101 7 [2,0,1,0,0,6,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20932
  decide +kernel

theorem step9410 : Forces 13 101 7 [2,0,1,0,0,0,6,0,5,0,4,3] [] Required := by
  refine priced 10001 [(238,p 0x64c524c9683934cf1c83162882),(119,p 0x64c524992839344d1883122082),(119,p 0x64c52499283933cb1483122082),(417,p 0x64c52499283913cb1483122082),(476,p 0x64c52499283913cb1483121882),(119,p 0x64b52499283913cb1483121882),(298,p 0x10840d14a50e1882)] ?_
  decide +kernel

theorem step9411 : Forces 13 101 7 [2,0,1,0,0,0,0,6,5,0,4,3] [] Required := by
  refine priced 10000 [(887,p 0x64c524629055344d1883162882),(161,p 0x64c52452904d334b1483122082),(81,p 0x4cf34910830e1882),(121,p 0x4cf18a50e1882),(81,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step9412 : Forces 13 101 7 [2,0,1,0,0,0,0,0,5,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step3597 : Forces 13 101 6 [2,0,1,0,0,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step9405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9406⟩, True.intro⟩, step9407⟩, step9408⟩, step9409⟩, step9410⟩, step9411⟩, True.intro⟩, step9412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3598 : Forces 13 101 6 [2,0,1,0,0,0,0,0,0,5,4,3] [] Required := by
  refine priced 10000 [(48,p 0x6595d54d120831a3082),(104,p 0x6595d54cf1c831a3082),(48,p 0x6595d544f1c831a3082),(19,p 0x6595d144f1c83162882),(200,p 0x6595d144d1883162882),(200,p 0x65955144d1883162882),(19,p 0x65755144d1883162882),(19,p 0x6574513cd1483162882),(57,p 0x6574513cb1483122082),(38,p 0x6554513cb1483122082),(19,p 0x55545134b1483122082),(915,p 0x55144f34910830e1882)] ?_
  decide +kernel

theorem step34 : Forces 13 101 3 [0,2,1,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(251,p 0x1965965955344d18830c410b),(171,p 0x196596594d344d18830c410b),(251,p 0x196596554d13cb14830a410b),(164,p 0x196596534d13cb14830a4109),(178,p 0x196595534d13cb1083084109),(98,p 0x1965955345134b1083084109),(7,p 0x1965955345134b1083084107),(171,p 0x196595534513491083084107),(181,p 0x32cb2aa689e6884207),(101,p 0x32cb29a689e6884207),(4,p 0xcb2ca68a278c5287),(177,p 0xcb2ba68a278c5287),(321,p 0x3262d625291e68a5287),(1988,p 0x18c603)] ?_
  decide +kernel

theorem step35 : Forces 13 101 3 [0,0,1,2,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0x196596594d344729029462cb),(1,p 0xcb2cb29a689e3148249),(1,p 0xcb2ca69a279a29481c7),(6,p 0x18c603)] ?_
  decide +kernel

theorem step36 : Forces 13 101 3 [0,0,1,0,2,0,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(233,p 0x1965965965528c51e39063cf),(310,p 0x1965965955120c51a31062cb),(38,p 0x1965965555120c51a31062cb),(310,p 0x196596554d120c51629062cb),(39,p 0x196596534d120c51629062cb),(58,p 0x32cb2aa289e398a1c7),(349,p 0x32cae9a279a318a1c7),(1589,p 0xc96b583),(2074,p 0x18c603)] ?_
  decide +kernel

theorem step37 : Forces 13 101 3 [0,0,1,0,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(10,p 0x1965965954a39899e390634d),(147,p 0x196596574c939899e390634d),(10,p 0x196596574c939889a310634d),(629,p 0x196596574c939889a3106249),(216,p 0x196596554c839879a2106249),(216,p 0x196595534483986922106249),(245,p 0x196594d13c739869221061c7),(246,p 0x196574d13c7398314a1c7),(540,p 0xc96b583),(2741,p 0x18c603)] ?_
  decide +kernel

theorem step38 : Forces 13 101 3 [0,0,1,0,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 10001 [(10,p 0x1965965931072699e39062cb),(98,p 0x1965965525072289e39062cb),(188,p 0x1965965525072289a2906249),(532,p 0x196596552507228962906249),(99,p 0x196595d32507228962906249),(187,p 0x196595d32507227962906249),(346,p 0x196595d32507227962906247),(88,p 0x196595d32507227962106247),(99,p 0x196595d32107227962106247),(20,p 0x196594d121071e394a1c7),(118,p 0x3262d625291a294a1c5),(582,p 0xc96b583),(2958,p 0x18c603)] ?_
  decide +kernel

theorem step39 : Forces 13 101 3 [0,0,1,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 9999 [(332,p 0x1965964c4a0ca689a310634b),(71,p 0x1965964b4a09a689a310634b),(332,p 0x1965964b4a09a689a31062cb),(60,p 0x196595cb4a09a26962906249),(83,p 0x196594c94a08a26962906247),(285,p 0x196594c94a08a269621061c7),(83,p 0x196594c94a08a269221061c7),(83,p 0x196594c94a089e69221061c7),(201,p 0x65965325282279a21081c7),(83,p 0x6595d325282269621081c7),(3630,p 0x18c603)] ?_
  decide +kernel

theorem step40 : Forces 13 101 3 [0,0,1,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(204,p 0x196593149329a699a31062c9),(204,p 0x1965931492e9a699a31062c9),(204,p 0x1965931492e9a679a29062c9),(102,p 0x196593149269a679629062c9),(102,p 0x196593149269a279629062c9),(102,p 0x196593149269a27962906249),(306,p 0x1965931492699e7962906249),(205,p 0x1965931492699e7962106247),(204,p 0x19316b2679e314a1c7),(204,p 0x192d6b0c6303),(3469,p 0x18c603)] ?_
  decide +kernel

theorem step41 : Forces 13 101 3 [0,0,1,0,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10003 [(50,p 0x1964c5a8cb2baa89e390634d),(273,p 0x1964c5a8cb2aaa89e390634d),(50,p 0x1964c5a8cb2aa689a31062cb),(249,p 0x1964c5a8cb2aa689a3106249),(50,p 0x1964c5a8cb2aa27962906249),(149,p 0x1964c5a8aa689e79629061c7),(149,p 0x1964c5a8aa289e79629061c7),(149,p 0x1964c5a8aa289e69621061c7),(100,p 0x1964c5a8aa289e69221061c7),(348,p 0x1964c5a8aa289a59221061c7),(100,p 0x659316a2a8a269621081c7),(49,p 0x659316a268a269621081c7),(100,p 0x1964c5a89a279a294a1c7),(3184,p 0x18c603)] ?_
  decide +kernel

theorem step42 : Forces 13 101 3 [0,0,1,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10003 [(556,p 0x19318b32cb29a689a31062cb),(555,p 0x19318b32ca69a27962906249),(556,p 0x19318b329a689e79221061c7),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step269 : Forces 13 101 4 [0,0,1,0,0,0,0,0,0,0,0,2] [3] Required := by
  refine priced 18 [(1,p 0xcb2cb29a689e29062cb),(1,p 0xcb2ca69a279a2106249),(1,p 0x32ca69a279a29081c7),(6,p 0x3)] ?_
  decide +kernel

theorem step1162 : Forces 13 101 5 [3,0,1,0,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d344f1483162882),(1,p 0x6596534d13cd1083122082),(1,p 0x196534d13cd14840e1882)] ?_
  decide +kernel

theorem step1163 : Forces 13 101 5 [3,4,1,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(161,p 0x32cb2aaa9a268c41862083102),(323,p 0x32cb2aa689e68a41852082902),(322,p 0x32caaaa689e58a41842082102),(162,p 0x32caa9a279a48841842082102),(645,p 0x32baa9a279a48841842082102),(1613,p 0xcaa9a279a294a),(645,p 0x2a9a279a294a)] ?_
  decide +kernel

theorem step1164 : Forces 13 101 5 [3,0,1,4,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(179,p 0x32cb2caa9a241481ca3162882),(90,p 0x32cb2aa689e39481ca3162882),(18,p 0x32cb2aa689e314818a3122082),(788,p 0x32cb2aa689a314818a3122082),(90,p 0x32cb29a689a314818a3122082),(18,p 0x32caa9a689a314818a3122082),(376,p 0x32ca69a6896294814a3122082),(18,p 0x32ca68a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step3599 : Forces 13 101 6 [3,0,1,0,4,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step3600 : Forces 13 101 6 [3,5,1,0,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(139,p 0x196596554c831478c41862083102),(139,p 0x196595554c831478c41862082902),(416,p 0x1965955544831468a41852082902),(278,p 0x196554d13c631448841842082102),(1667,p 0x6554d13c63182108),(555,p 0x32aa689e318c),(834,p 0xaa689e318c)] ?_
  decide +kernel

theorem step3601 : Forces 13 101 6 [3,0,1,5,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

theorem step3602 : Forces 13 101 6 [3,0,1,0,4,5,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(667,p 0x1965965524e612728f1c831a3082),(166,p 0x1965955120e610728b14830e1882),(167,p 0x196554d11ce60e1882),(500,p 0x6594d11ce70e1882)] ?_
  decide +kernel

theorem step3603 : Forces 13 101 6 [3,0,1,0,4,0,5,0,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step3604 : Forces 13 101 6 [3,0,1,0,4,0,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(417,p 0x1965931282a990628d1883162882),(277,p 0x1965931282a890628d1883162882),(139,p 0x1965729282a890628d1883162882),(417,p 0x1965525282288e628b14830e1882),(417,p 0xcaa4a5244d18c50e1882)] ?_
  decide +kernel

theorem step3605 : Forces 13 101 6 [3,0,1,0,4,0,0,0,5,0,0,2] [] Required := by
  refine priced 9999 [(238,p 0x1964c524cae992628f1c831a3082),(286,p 0x1964c524caa992628d1883162882),(95,p 0x1964c524ba6990628d1883162882),(571,p 0x1964c5249a678e628b1483121882),(334,p 0xc94a5113cd18c50e1882),(95,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step3606 : Forces 13 101 6 [3,0,1,0,4,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x19316a32caea92629120831a3082),(104,p 0x19316a32caea92628f1c831a3082),(48,p 0x19316a32caea90628f1c831a3082),(19,p 0x19316a32cae890628f1c83162882),(200,p 0x19316a32cae890628d1883162882),(200,p 0x19316a32caa890628d1883162882),(19,p 0x19316a32baa890628d1883162882),(19,p 0x19316a32ba288e628d1483162882),(57,p 0x19316a32ba288e628b1483122082),(38,p 0x19316a32aa288e628b1483122082),(19,p 0x19316a2aaa288c628b1483122082),(915,p 0x19316a2a8a278c628910830e1882)] ?_
  decide +kernel

theorem step9413 : Forces 13 101 7 [3,0,1,0,4,0,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9414 : Forces 13 101 7 [3,6,1,0,4,0,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9415 : Forces 13 101 7 [3,0,1,6,4,0,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9416 : Forces 13 101 7 [3,0,1,0,4,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x65965524e612728f1c831a3082),(333,p 0x65965324e610728d1883162082),(667,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step47988 : Forces 13 101 9 [3,0,1,0,4,0,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step47989 : Forces 13 101 9 [3,8,1,0,4,0,6,0,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xcaa990838f1cc5162906),(1,p 0x264210)] ?_
  decide +kernel

theorem step47990 : Forces 13 101 9 [3,0,1,8,4,0,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step47991 : Forces 13 101 9 [3,0,1,0,4,8,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step98231 : Forces 13 101 10 [3,0,1,0,4,0,6,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step251166 : Forces 13 101 12 [3,9,1,0,4,0,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251167 : Forces 13 101 12 [3,9,1,11,4,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step251168 : Forces 13 101 12 [3,9,1,0,4,11,6,8,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0xcb26250292712930949488c41862083102),(1111,p 0x194c94a02908),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step251169 : Forces 13 101 12 [3,9,1,0,4,0,6,8,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step251170 : Forces 13 101 12 [3,9,1,0,4,0,6,8,0,11,5,2] [] Required := by
  refine priced 10000 [(833,p 0x64a4a04a4e44831458a41852082902),(834,p 0xa92940f1cc5162906),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step164239 : Forces 13 101 11 [3,9,1,0,4,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step251166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251167⟩, True.intro⟩, step251168⟩, True.intro⟩, True.intro⟩, step251169⟩, step251170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98232 : Forces 13 101 10 [3,9,1,0,4,0,6,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step164239
  decide +kernel

theorem step98233 : Forces 13 101 10 [3,0,1,9,4,0,6,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 8 14 ?_
  decide +kernel

theorem step98234 : Forces 13 101 10 [3,0,1,0,4,9,6,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98235 : Forces 13 101 10 [3,0,1,0,4,0,6,8,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40b51c992628f1883162882),(1,p 0xc98a48c520990628d1483162882)] ?_
  decide +kernel

theorem step98236 : Forces 13 101 10 [3,0,1,0,4,0,6,8,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47992 : Forces 13 101 9 [3,0,1,0,4,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step98231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98232⟩, True.intro⟩, step98233⟩, True.intro⟩, step98234⟩, True.intro⟩, True.intro⟩, step98235⟩, step98236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47993 : Forces 13 101 9 [3,0,1,0,4,0,6,0,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step47994 : Forces 13 101 9 [3,0,1,0,4,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step20933 : Forces 13 101 8 [3,0,1,0,4,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step47988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47989⟩, True.intro⟩, step47990⟩, True.intro⟩, step47991⟩, True.intro⟩, step47992⟩, step47993⟩, step47994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9417 : Forces 13 101 7 [3,0,1,0,4,0,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step20933
  decide +kernel

theorem step47995 : Forces 13 101 9 [3,0,1,0,4,0,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step47996 : Forces 13 101 9 [3,8,1,0,4,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x32c98941344831468c41852082902),(455,p 0xca64a5044f18c5122106),(454,p 0x5494a489a318a),(455,p 0x252922318c),(454,p 0x39ce)] ?_
  decide +kernel

theorem step47997 : Forces 13 101 9 [3,0,1,8,4,0,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step47998 : Forces 13 101 9 [3,0,1,0,4,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(417,p 0x32992941120e60e728910830e1882),(417,p 0x194c94a088e730910830e1882)] ?_
  decide +kernel

theorem step98237 : Forces 13 101 10 [3,0,1,0,4,0,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step251171 : Forces 13 101 12 [3,9,1,0,4,0,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251172 : Forces 13 101 12 [3,9,1,11,4,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step251173 : Forces 13 101 12 [3,9,1,0,4,11,8,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xcaa4a502527162906)] ?_
  decide +kernel

theorem step251174 : Forces 13 101 12 [3,9,1,0,4,0,8,6,11,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0xc98a48c520628e4c931478e41862082902),(179,p 0xc98a48c520628e4c931468c41852082902),(357,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step251175 : Forces 13 101 12 [3,9,1,0,4,0,8,6,0,11,5,2] [] Required := by
  refine priced 10000 [(833,p 0x64a4a04a4e44831458a41852082902),(834,p 0xa92940f1cc5162906),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step164240 : Forces 13 101 11 [3,9,1,0,4,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step251171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251172⟩, True.intro⟩, step251173⟩, True.intro⟩, True.intro⟩, step251174⟩, step251175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98238 : Forces 13 101 10 [3,9,1,0,4,0,8,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step164240
  decide +kernel

theorem step98239 : Forces 13 101 10 [3,0,1,9,4,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 5 6 8 14 ?_
  decide +kernel

theorem step98240 : Forces 13 101 10 [3,0,1,0,4,9,8,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98241 : Forces 13 101 10 [3,0,1,0,4,0,8,6,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40b51c992628f1883162882),(1,p 0xc98a48c520990628d1483162882)] ?_
  decide +kernel

theorem step98242 : Forces 13 101 10 [3,0,1,0,4,0,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47999 : Forces 13 101 9 [3,0,1,0,4,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step98237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98238⟩, True.intro⟩, step98239⟩, True.intro⟩, step98240⟩, True.intro⟩, True.intro⟩, step98241⟩, step98242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48000 : Forces 13 101 9 [3,0,1,0,4,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a990628d1883162882)] ?_
  decide +kernel

theorem step48001 : Forces 13 101 9 [3,0,1,0,4,0,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step20934 : Forces 13 101 8 [3,0,1,0,4,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step47995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47996⟩, True.intro⟩, step47997⟩, True.intro⟩, step47998⟩, step47999⟩, True.intro⟩, step48000⟩, step48001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9418 : Forces 13 101 7 [3,0,1,0,4,0,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step20934
  decide +kernel

theorem step9419 : Forces 13 101 7 [3,0,1,0,4,0,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(307,p 0x64c524cae992628f1c831a3082),(289,p 0x64c524caa990628d1883162882),(72,p 0x64c5249a688e628b1483121882),(433,p 0x64c5249a678e628b1483121882),(72,p 0x64c5249a678e628b14830e1882),(271,p 0x14a5113cd18c50e1882),(181,p 0x44f18c60e1882)] ?_
  decide +kernel

theorem step9420 : Forces 13 101 7 [3,0,1,0,4,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(278,p 0x32caa890628f1883162882),(1111,p 0x329a278e628b14830e1882),(833,p 0x2a8a278c628b10830e1882),(556,p 0x89e318c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step3607 : Forces 13 101 6 [3,0,1,0,4,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9414⟩, True.intro⟩, step9415⟩, True.intro⟩, step9416⟩, step9417⟩, step9418⟩, step9419⟩, step9420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1165 : Forces 13 101 5 [3,0,1,0,4,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3600⟩, True.intro⟩, step3601⟩, True.intro⟩, step3602⟩, step3603⟩, step3604⟩, step3605⟩, step3606⟩, step3607⟩, True.intro⟩
  decide +kernel

end Pure13L101
