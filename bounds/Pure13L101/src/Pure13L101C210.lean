import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81 : Forces 13 101 4 [1,0,2,0,0,0,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594d344f1483162882),(1,p 0x196596534d13cd1083122082),(1,p 0x6596534d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step82 : Forces 13 101 4 [1,3,2,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(251,p 0xcb2cb2caa9a268c41862082902),(171,p 0xcb2cb2ca69a268c41862082902),(251,p 0xcb2cb2aa689e58a41852082902),(164,p 0xcb2cb29a689e58a41852082102),(178,p 0xcb2caa9a689e58841842082102),(98,p 0xcb2caa9a289a58841842082102),(7,p 0x6596554d144d2c420c2104),(171,p 0x6596554d144d24420c2104),(181,p 0xcb2caa9a279a2108),(101,p 0xcb2ca69a279a2108),(4,p 0x32cb29a289e314a),(177,p 0x32cae9a289e314a),(321,p 0xc98b5894a479a294a),(1988,p 0x6318)] ?_
  decide +kernel

theorem step83 : Forces 13 101 4 [1,0,2,3,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10004 [(198,p 0xcb2cb2cb2ba2414820a31a3082),(39,p 0xcb2cb2cae99e39481ca3162882),(237,p 0xcb2cb2baa89e314818a3162882),(40,p 0xcb2cb2ba689e314818a3122082),(277,p 0xcb2cb29a689e314814a3122082),(39,p 0xcb2cb29a689a314814a3122082),(296,p 0xcb2caa9a289a294814a3122082),(317,p 0x6596554d144d14a4122082)] ?_
  decide +kernel

theorem step390 : Forces 13 101 5 [1,0,2,0,3,0,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca6990628f1483162882),(1,p 0xcb2cb29a688e628d1083122082),(1,p 0x32cb29a689e318a14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step391 : Forces 13 101 5 [1,4,2,0,3,0,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596595d54c831478c41862083102),(385,p 0x65965955344731468a41852082902),(384,p 0x6596574d344731458841842082102),(289,p 0x6596554d144731458841842082102),(384,p 0x6596554d13c631458841842082102),(1026,p 0xcb2aa699e318c),(353,p 0xcaeaa689e318c),(96,p 0x18c60a52889e318c),(352,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step392 : Forces 13 101 5 [1,0,2,4,3,0,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0x32cb2cb29a6418a1cc4162882),(1,p 0x32cb2ca69a2398a18c4122082),(1,p 0x196594d344f18c50e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step393 : Forces 13 101 5 [1,0,2,0,3,4,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0x65965965524e612728d1883162882),(192,p 0x65965955320e610728d1883162882),(128,p 0x6596574d31ce60e728b14830e1882),(769,p 0x6596554d11ce60e728b14830e1882),(129,p 0x196574d120e70e1882),(32,p 0x196574d11ce70e1882),(128,p 0x196554d11ce70e1882),(32,p 0x3262d64d11ce70e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step394 : Forces 13 101 5 [1,0,2,0,3,0,4,0,0,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0x65965964a41c992628d1883162882),(192,p 0x65965954941c890628d1883162882),(128,p 0x6596574c941c78e628b14830e1882),(769,p 0x6596554c841c78e628b14830e1882),(129,p 0xcb2ba6890838d18c50e1882),(32,p 0x32cae990840d18c50e1882),(32,p 0x32caa990840d18c50e1882),(96,p 0x65955321080e1882),(32,p 0xc98b59321080e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step395 : Forces 13 101 5 [1,0,2,0,3,0,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(278,p 0x65965931282a992628f1883162882),(278,p 0x65965931282a890628f1883162882),(277,p 0x65965931282a890628d1883162882),(556,p 0x196594c94a089e398a14840e1882),(555,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step396 : Forces 13 101 5 [1,0,2,0,3,0,0,0,4,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0x65964c524caa992628d1883162882),(192,p 0x65964c524aa6890628d1883162882),(128,p 0x65964b5249a678e628b14830e1882),(769,p 0x65964a5249a278e628b14830e1882),(129,p 0x32c96a51144d18c50e1882),(32,p 0x32c96a5113cd18c50e1882),(32,p 0x32c94a5113cd18c50e1882),(96,p 0x32c94a5111ce70e1882),(32,p 0xc98b5911ce70e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step397 : Forces 13 101 5 [1,0,2,0,3,0,0,0,0,4,0,0] [] Required := by
  refine priced 10001 [(449,p 0x659316a32caa992628d1883162882),(192,p 0x659316a32aa6890628d1883162882),(128,p 0x659316a2e9a678e628b14830e1882),(769,p 0x659316a2a9a278e628b14830e1882),(129,p 0xcb25ad44d144d18c50e1882),(32,p 0xcb25ad44d13cd18c50e1882),(32,p 0x3262d64d13cd18c50e1882),(128,p 0x3262d64d11ce70e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step398 : Forces 13 101 5 [1,0,2,0,3,0,0,0,0,0,4,0] [] Required := by
  refine priced 10001 [(82,p 0x64c62ccb2cae992628f1c831a3082),(656,p 0x64c62ccb2baa990628d1883162882),(246,p 0x64c62ccae9a278e628b14830e1882),(327,p 0x64c62ccaa9a278e628b14830e1882),(328,p 0xc98c5974d144d18c50e1882),(82,p 0x64c62c4a521ce70e1882)] ?_
  decide +kernel

theorem step1512 : Forces 13 101 6 [1,0,2,0,3,0,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step1513 : Forces 13 101 6 [1,5,2,0,3,0,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(161,p 0x196595554c831468c41862083102),(323,p 0x1965955344731468a41852082902),(322,p 0x1965555344731458a41842082102),(162,p 0x196554d13c631448841842082102),(645,p 0x195d54d13c631448841842082102),(1613,p 0x32aa689e318c),(645,p 0xaa689e318c)] ?_
  decide +kernel

theorem step1514 : Forces 13 101 6 [1,0,2,5,3,0,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

theorem step1515 : Forces 13 101 6 [1,0,2,0,3,5,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(449,p 0x1965965524e612728d1883162882),(192,p 0x1965955320e610728d1883162882),(128,p 0x196574d31ce60e728b14830e1882),(769,p 0x196554d11ce60e728b14830e1882),(129,p 0x6574d120e70e1882),(32,p 0x6574d11ce70e1882),(128,p 0x6554d11ce70e1882),(32,p 0x62d64d11ce70e1882),(737,p 0x5ad6)] ?_
  decide +kernel

theorem step1516 : Forces 13 101 6 [1,0,2,0,3,0,5,0,0,0,0,4] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step1517 : Forces 13 101 6 [1,0,2,0,3,0,0,5,0,0,0,4] [] Required := by
  refine priced 10000 [(625,p 0x1965931282a990628d1883162882),(62,p 0x196592d282a890628d1883162882),(250,p 0x19657292826890628d1483162882),(219,p 0x19655252822890628b14830e1882),(407,p 0xcae4a5244d18c50e1882)] ?_
  decide +kernel

theorem step1518 : Forces 13 101 6 [1,0,2,0,3,0,0,0,5,0,0,4] [] Required := by
  refine priced 10004 [(152,p 0x1964c524cae992628f1c831a3082),(454,p 0x1964c524baa990628d1883162882),(152,p 0x1964c524ba6990628d1883162882),(454,p 0x1964c5249a678e628b14830e1882),(303,p 0xc94a5113cd18c50e1882),(152,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step1519 : Forces 13 101 6 [1,0,2,0,3,0,0,0,0,5,0,4] [] Required := by
  refine priced 40 [(2,p 0x19316a32caa990628f1883162882),(1,p 0x19316a32caa890628d1883162882),(4,p 0x19316a2a8a278c628910830e1882)] ?_
  decide +kernel

theorem step4365 : Forces 13 101 7 [1,0,2,0,3,0,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4366 : Forces 13 101 7 [1,6,2,0,3,0,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step4367 : Forces 13 101 7 [1,0,2,6,3,0,0,0,0,0,5,4] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step4368 : Forces 13 101 7 [1,0,2,0,3,6,0,0,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11093 : Forces 13 101 8 [1,0,2,0,3,0,6,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11094 : Forces 13 101 8 [1,7,2,0,3,0,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11095 : Forces 13 101 8 [1,0,2,7,3,0,6,0,0,0,5,4] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11096 : Forces 13 101 8 [1,0,2,0,3,7,6,0,0,0,5,4] [] Required := by
  refine priced 10002 [(129,p 0x32cb2620e310618829120831e3882),(355,p 0x32cae520e250612828f1c831a3082),(677,p 0x195d3210710830b14830e1882),(549,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step11097 : Forces 13 101 8 [1,0,2,0,3,0,6,7,0,0,5,4] [] Required := by
  refine priced 10000 [(312,p 0x32c96940a49c890628b1483162882),(313,p 0x32c94940949c890628b1483162882),(1250,p 0x32a92940949c88e628b14830e1882)] ?_
  decide +kernel

theorem step11098 : Forces 13 101 8 [1,0,2,0,3,0,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(385,p 0x32629264b41c992628f1c831a3082),(1153,p 0x325a924c941c78e628b14830e1882),(385,p 0x21080e1882)] ?_
  decide +kernel

theorem step11099 : Forces 13 101 8 [1,0,2,0,3,0,6,0,0,7,5,4] [] Required := by
  refine priced 10000 [(577,p 0x1964b41c890628d1883162882),(192,p 0x194c841c78e628b14830e1882),(769,p 0x154c841c78e628b10830e1882),(385,p 0x1344841c78e628b10830e1882)] ?_
  decide +kernel

theorem step4369 : Forces 13 101 7 [1,0,2,0,3,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step11093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11094⟩, True.intro⟩, step11095⟩, True.intro⟩, step11096⟩, True.intro⟩, step11097⟩, step11098⟩, step11099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4370 : Forces 13 101 7 [1,0,2,0,3,0,0,6,0,0,5,4] [] Required := by
  refine priced 10001 [(417,p 0x65931282a990628d1883162882),(416,p 0x6592d2826890628d1883162882),(417,p 0x65525282688e628b14830e1882),(417,p 0x2e4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4371 : Forces 13 101 7 [1,0,2,0,3,0,0,0,6,0,5,4] [] Required := by
  refine priced 9999 [(238,p 0x64c524cae992628f1c831a3082),(286,p 0x64c524caa992628d1883162882),(95,p 0x64c524ba6990628d1883162882),(571,p 0x64c5249a678e628b1483121882),(334,p 0x14a5113cd18c50e1882),(95,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step4372 : Forces 13 101 7 [1,0,2,0,3,0,0,0,0,6,5,4] [] Required := by
  refine priced 10004 [(417,p 0x32cae890628d1883162882),(139,p 0x32ca6890628d1883162882),(555,p 0x2e9a288e628b14830e1882),(556,p 0x2a9a278e628b14830e1882),(277,p 0x4d13cd18c50e1882)] ?_
  decide +kernel

theorem step1520 : Forces 13 101 6 [1,0,2,0,3,0,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step4365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4366⟩, True.intro⟩, step4367⟩, True.intro⟩, step4368⟩, step4369⟩, step4370⟩, step4371⟩, step4372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399 : Forces 13 101 5 [1,0,2,0,3,0,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1513⟩, True.intro⟩, step1514⟩, True.intro⟩, step1515⟩, step1516⟩, step1517⟩, step1518⟩, step1519⟩, step1520⟩, True.intro⟩
  decide +kernel

theorem step84 : Forces 13 101 4 [1,0,2,0,3,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391⟩, True.intro⟩, step392⟩, True.intro⟩, step393⟩, step394⟩, step395⟩, step396⟩, step397⟩, step398⟩, step399⟩
  decide +kernel

theorem step400 : Forces 13 101 5 [1,0,2,0,0,3,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc44f1483162882),(1,p 0xcb2cb29a641cc3cd1083122082),(1,p 0x32cb29a688e730d14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step401 : Forces 13 101 5 [1,4,2,0,0,3,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596595d524e62278c41862083102),(385,p 0x65965955320e61e68a41852082902),(384,p 0x6596574d320e61e58841842082102),(289,p 0x6596554d120e61e58841842082102),(384,p 0x6596554d11ce61a58841842082102),(1026,p 0x6595534c739c294a),(353,p 0x65755344739c294a),(96,p 0xc630529444739c294a),(352,p 0x318c14a50739c294a)] ?_
  decide +kernel

theorem step402 : Forces 13 101 5 [1,0,2,4,0,3,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414818a31a3082),(52,p 0x65965965524e622414818a3162082),(769,p 0x32cb2caa990730f1ca4122082),(154,p 0x32cb2caa890730d18a4122082),(154,p 0x32cb29a6890730d18a4122082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step403 : Forces 13 101 5 [1,0,2,0,4,3,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0x65965965524e612728d1883162882),(192,p 0x65965955320e610728d1883162882),(128,p 0x6596574d31ce60e728b14830e1882),(769,p 0x6596554d11ce60e728b14830e1882),(129,p 0x196574d120e70e1882),(32,p 0x196574d11ce70e1882),(128,p 0x196554d11ce70e1882),(32,p 0x3262d64d11ce70e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step404 : Forces 13 101 5 [1,0,2,0,0,3,4,0,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0x65965964941c4a0c4cf1c831a3082),(488,p 0x6596595c941c4a0c44d1883122082),(366,p 0x6596554c841c420c3c91083122082),(122,p 0x6596554c841c420c3c910830e1882),(487,p 0xcb2caa4a1034910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step405 : Forces 13 101 5 [1,0,2,0,0,3,0,4,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0x65965931282649cc4cf1c831a3082),(488,p 0x6596592d282649cc44d1883122082),(366,p 0x65965525282241cc3c91083122082),(122,p 0x65965525282241cc3c910830e1882),(487,p 0x65965525281e39cc34910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step406 : Forces 13 101 5 [1,0,2,0,0,3,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0x65964c524ca649cc4cf1c831a3082),(488,p 0x65964c524ba649cc44d1883122082),(366,p 0x65964a5249a241cc3c91083122082),(122,p 0x65964a5249a241cc3c910830e1882),(487,p 0x65964a52499e39cc34910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step407 : Forces 13 101 5 [1,0,2,0,0,3,0,0,0,4,0,0] [] Required := by
  refine priced 10002 [(244,p 0x659316a32ca649cc4cf1c831a3082),(488,p 0x659316a32ba649cc44d1883122082),(366,p 0x659316a2a9a241cc3c91083122082),(122,p 0x659316a2a9a241cc3c910830e1882),(487,p 0x659316a2a99e39cc34910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step408 : Forces 13 101 5 [1,0,2,0,0,3,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(254,p 0x64c62ccb2ba649cc44d1883162882),(424,p 0x64c62ccb2ba649cc44d1883122082),(339,p 0x64c62ccb2aa649cc3cd1883122082),(169,p 0x64c62ccaa9a239cc34910830e1882),(339,p 0x64c62cca68a239cc34910830e1882),(170,p 0x64c62cba689e39cc34910830e1882),(169,p 0x64c62caa689e39cc18a50e1882)] ?_
  decide +kernel

theorem step1521 : Forces 13 101 6 [1,0,2,0,0,3,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step1522 : Forces 13 101 6 [1,5,2,0,0,3,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(161,p 0x1965955524e62268c41862083102),(323,p 0x1965955320e61e68a41852082902),(322,p 0x1965555320e61e58a41842082102),(162,p 0x196554d11ce61a48841842082102),(645,p 0x195d54d11ce61a48841842082102),(1613,p 0x1955344739c294a),(645,p 0x55344739c294a)] ?_
  decide +kernel

theorem step1523 : Forces 13 101 6 [1,0,2,5,0,3,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(179,p 0x1965965524e62241481ca3162882),(90,p 0x1965955320e61e39481ca3162882),(18,p 0x1965955320e61e314818a3122082),(788,p 0x1965955320e61a314818a3122082),(90,p 0x196594d320e61a314818a3122082),(18,p 0x196554d320e61a314818a3122082),(376,p 0x196534d320e616294814a3122082),(18,p 0x1965345120e616294814a3122082),(143,p 0x64a52839ce),(359,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1524 : Forces 13 101 6 [1,0,2,0,5,3,0,0,0,0,0,4] [] Required := by
  refine priced 10004 [(426,p 0x1965965528e612728f1c831a3082),(319,p 0x1965965324e610728d18831a3082),(106,p 0x65955344739839ca14840e1882),(426,p 0x32caa89e39cc1ce50e1882),(106,p 0x1965344f1ce60e1882)] ?_
  decide +kernel

theorem step1525 : Forces 13 101 6 [1,0,2,0,0,3,5,0,0,0,0,4] [] Required := by
  refine priced 10001 [(909,p 0x196594c941c4a0c44d1483122082),(455,p 0x196594c941c420c3cd1083122082),(454,p 0x1965544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step1526 : Forces 13 101 6 [1,0,2,0,0,3,0,5,0,0,0,4] [] Required := by
  refine priced 10004 [(92,p 0x1965931282a51cc4cf18831a3082),(46,p 0x1965931282a51cc44f18831a3082),(137,p 0x1965931282649cc44f18831a3082),(184,p 0x1965931282649cc44d18831a3082),(46,p 0x196592d282649cc44d18831a3082),(229,p 0x196592d282649cc44d1883122082),(46,p 0x1965525282241cc3491083122082),(780,p 0x1965525282241cc34910830e1882),(46,p 0x195d325282241cc34910830e1882)] ?_
  decide +kernel

theorem step1527 : Forces 13 101 6 [1,0,2,0,0,3,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c524ba649cc44d1883122082),(937,p 0x1964c524aa649cc3cd1883122082),(312,p 0x195ca52499e39cc18a50e1882),(313,p 0xc5ac39ce14a50e1882)] ?_
  decide +kernel

theorem step1528 : Forces 13 101 6 [1,0,2,0,0,3,0,0,0,5,0,4] [] Required := by
  refine priced 40 [(2,p 0x19316a32caa49cc44f1883162882),(1,p 0x19316a32caa41cc44d1883162882),(4,p 0x19316a2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step4373 : Forces 13 101 7 [1,0,2,0,0,3,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step4374 : Forces 13 101 7 [1,6,2,0,0,3,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step4375 : Forces 13 101 7 [1,0,2,6,0,3,0,0,0,0,5,4] [] Required := by
  refine priced 10001 [(870,p 0x6595d324e622314818a3122082),(434,p 0x32ba6890730f18a4122082),(435,p 0xba689e39cc18a50e1882),(435,p 0x1084)] ?_
  decide +kernel

theorem step4376 : Forces 13 101 7 [1,0,2,0,6,3,0,0,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step4377 : Forces 13 101 7 [1,0,2,0,0,3,6,0,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step4378 : Forces 13 101 7 [1,0,2,0,0,3,0,6,0,0,5,4] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step4379 : Forces 13 101 7 [1,0,2,0,0,3,0,0,6,0,5,4] [] Required := by
  refine priced 16 [(2,p 0x64c524aa649cc3cd1883122082),(1,p 0x54a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step4380 : Forces 13 101 7 [1,0,2,0,0,3,0,0,0,6,5,4] [] Required := by
  refine priced 10001 [(61,p 0x32cb261cc65120831e3882),(23,p 0x32caa51cc44f1c831a3082),(107,p 0x32caa51cc44d18831a3082),(23,p 0x32ba649cc44d18831a3082),(209,p 0x32ba241cc44d1883122082),(567,p 0x32aa241cc3cd1483122082),(162,p 0x2a9a241cc3c910830e1882),(446,p 0x2a9a241cc34910830e1882),(162,p 0xaa278e730d10840e1882)] ?_
  decide +kernel

theorem step1529 : Forces 13 101 6 [1,0,2,0,0,3,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step4373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4374⟩, True.intro⟩, step4375⟩, step4376⟩, True.intro⟩, step4377⟩, step4378⟩, step4379⟩, step4380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409 : Forces 13 101 5 [1,0,2,0,0,3,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1522⟩, True.intro⟩, step1523⟩, step1524⟩, True.intro⟩, step1525⟩, step1526⟩, step1527⟩, step1528⟩, step1529⟩, True.intro⟩
  decide +kernel

theorem step85 : Forces 13 101 4 [1,0,2,0,0,3,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step401⟩, True.intro⟩, step402⟩, step403⟩, True.intro⟩, step404⟩, step405⟩, step406⟩, step407⟩, step408⟩, step409⟩
  decide +kernel

theorem step86 : Forces 13 101 4 [1,0,2,0,0,0,3,0,0,0,0,0] [] Required := by
  refine priced 10 [(1,p 0xcb2cb299283913cb1483122082),(1,p 0xcb2caa99283913cb14830e1882)] ?_
  decide +kernel

theorem step87 : Forces 13 101 4 [1,0,2,0,0,0,0,3,0,0,0,0] [] Required := by
  refine priced 10002 [(411,p 0xcb2cb2625055344d1883162882),(222,p 0xcb2cb262504d344d1883162882),(126,p 0xcb2cb25a504d144d1483162882),(159,p 0xcb2cae52504d144b1483162882),(601,p 0xcb2ca64a5045134910830e1882),(32,p 0xcb2ca64a5044d2c910830e1882),(31,p 0x32caa4a5244d14a50e1882),(665,p 0x325ad6)] ?_
  decide +kernel

theorem step410 : Forces 13 101 5 [1,0,2,0,0,0,0,0,3,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2c98a4994d344f1483162882),(1,p 0xcb2c98a4934d13cd1083122082),(1,p 0xcb262944d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step411 : Forces 13 101 5 [1,4,2,0,0,0,0,0,3,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x65964c524baa9a278c41862083102),(385,p 0x65964c524aa689e68a41852082902),(384,p 0x65964b5249a689e58841842082102),(289,p 0x65964a5249a289e58841842082102),(384,p 0x65964a5249a279a58841842082102),(1026,p 0x659294a2679a294a),(353,p 0x657294a2279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step412 : Forces 13 101 5 [1,0,2,4,0,0,0,0,3,0,0,0] [] Required := by
  refine priced 10001 [(166,p 0x65964c524cae9a639481ca31a2882),(470,p 0x65964c524ca699e314818a3162882),(9,p 0x65964c524ba699e314814a3122082),(46,p 0x65964c5249a699e314814a3122082),(9,p 0x65964c5249a699e294814a3122082),(461,p 0x65964c5249a699e294814a3121882),(10,p 0x65964c5249a689e294814a3121882),(46,p 0x32cb262924d344f14a4121882),(9,p 0x32cb262924d33cf14a4121882),(64,p 0xcb2c98a4933cf18a50e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step413 : Forces 13 101 5 [1,0,2,0,4,0,0,0,3,0,0,0] [] Required := by
  refine priced 10000 [(192,p 0x65964c524caea92628f1c831a3082),(385,p 0x65964c524baa992628d1883162882),(577,p 0x65964c524aa678e628b1483122082),(192,p 0x32c94a5113cf18c50e1882),(192,p 0x3262d63cd18c50e1882),(1347,p 0x325ad6)] ?_
  decide +kernel

theorem step414 : Forces 13 101 5 [1,0,2,0,0,4,0,0,3,0,0,0] [] Required := by
  refine priced 10002 [(143,p 0x65964c524cae51cc4cf1c831a3082),(290,p 0x65964c524ca649cc4cd18831a3082),(320,p 0x65964c524aa649cc3cd1083122082),(28,p 0x65964c5249a641cc3cd1083122082),(319,p 0x65964c5249a641cc3cb1083122082),(234,p 0x65964b52499e39cc3c910830e1882),(183,p 0x1964a52899e39cc34910830e1882)] ?_
  decide +kernel

theorem step415 : Forces 13 101 5 [1,0,2,0,0,0,4,0,3,0,0,0] [] Required := by
  refine priced 10 [(1,p 0x65964c52499283913cb1483122082),(1,p 0x65964a52499283913cb14830e1882)] ?_
  decide +kernel

theorem step416 : Forces 13 101 5 [1,0,2,0,0,0,0,4,3,0,0,0] [] Required := by
  refine priced 10001 [(166,p 0x65964c52462905d34cf1c831a2882),(470,p 0x65964c52462904d33cd1883162882),(9,p 0x65964c5245a904d33cd1483122082),(46,p 0x32cb262924d33cd1483122082),(9,p 0x32cb262924d33cb1483122082),(461,p 0x32cb262924d33cb1483121882),(10,p 0x32cb262924d13cb1483121882),(46,p 0x32cb262924d13cb1083121882),(9,p 0x32cb262924cf3cb1083121882),(64,p 0x32cb262923cf34910830e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step417 : Forces 13 101 5 [1,0,2,0,0,0,0,0,3,4,0,0] [] Required := by
  refine priced 10001 [(166,p 0x659316a18b4995d34cf1c831a2882),(470,p 0x659316a18b4994d33cd1883162882),(9,p 0x659316a18b4974d33cd1483122082),(46,p 0x659316a18b4934d33cd1483122082),(9,p 0x659316a18b4934d33cb1483122082),(461,p 0x659316a18b4934d33cb1483121882),(10,p 0x659316a18b4934d13cb1483121882),(46,p 0x659316a18b4934d13cb1083121882),(9,p 0x659316a18b4934cf3cb1083121882),(64,p 0x659316a18b4933cf34910830e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step418 : Forces 13 101 5 [1,0,2,0,0,0,0,0,3,0,4,0] [] Required := by
  refine priced 10000 [(161,p 0x64c62cc98a4995d54cf1c831a3082),(323,p 0x64c62cc98a4994d344d1883162882),(161,p 0x64c62cc98a4974d33cd1883122082),(484,p 0x64c62cc98a4934d13cb1483122082),(161,p 0x64c62cc98a4934cf3c910830e1882),(162,p 0xc98c5913cd14a50e1882),(161,p 0x3263163cd14a50e1882)] ?_
  decide +kernel

theorem step1530 : Forces 13 101 6 [1,0,2,0,0,0,0,0,3,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step1531 : Forces 13 101 6 [1,5,2,0,0,0,0,0,3,0,0,4] [] Required := by
  refine priced 10001 [(161,p 0x1964c524aaa9a268c41862083102),(323,p 0x1964c524aa689e68a41852082902),(322,p 0x1964a524aa689e58a41842082102),(162,p 0x1964a5249a279a48841842082102),(645,p 0x195ca5249a279a48841842082102),(1613,p 0x19294a2279a294a),(645,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step1532 : Forces 13 101 6 [1,0,2,5,0,0,0,0,3,0,0,4] [] Required := by
  refine priced 10001 [(179,p 0x1964c524caa9a241481ca3162882),(90,p 0x1964c524aa689e39481ca3162882),(18,p 0x1964c524aa689e314818a3122082),(788,p 0x1964c524aa689a314818a3122082),(90,p 0x1964c5249a689a314818a3122082),(18,p 0x1964a5249a689a314818a3122082),(376,p 0x64c5289a6896294814a3122082),(18,p 0x64c5288a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1533 : Forces 13 101 6 [1,0,2,0,5,0,0,0,3,0,0,4] [] Required := by
  refine priced 10004 [(152,p 0x1964c524cae992628f1c831a3082),(454,p 0x1964c524baa990628d1883162882),(152,p 0x1964c524ba6990628d1883162882),(454,p 0x1964c5249a678e628b14830e1882),(303,p 0xc94a5113cd18c50e1882),(152,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step1534 : Forces 13 101 6 [1,0,2,0,0,5,0,0,3,0,0,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c524ba649cc44d1883122082),(937,p 0x1964c524aa649cc3cd1883122082),(312,p 0x195ca52499e39cc18a50e1882),(313,p 0xc5ac39ce14a50e1882)] ?_
  decide +kernel

theorem step1535 : Forces 13 101 6 [1,0,2,0,0,0,5,0,3,0,0,4] [] Required := by
  refine priced 6 [(1,p 0x1964c52499283933cb1483122082)] ?_
  decide +kernel

theorem step1536 : Forces 13 101 6 [1,0,2,0,0,0,0,5,3,0,0,4] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905d54d318831a3082),(148,p 0x1964c52462905534cd1883162882),(297,p 0x1964c524629055344d1483162882),(148,p 0x1964c52462904d344d1483162882),(370,p 0x1964c52462904d344d1483122082),(222,p 0x18b58f34b10840e1882),(371,p 0x18b58f34b10840a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step1537 : Forces 13 101 6 [1,0,2,0,0,0,0,0,3,5,0,4] [] Required := by
  refine priced 40 [(2,p 0x19316a18b49955344f1883162882),(1,p 0x19316a18b49955144d1883162882),(4,p 0xc98b51144f34910830e1882)] ?_
  decide +kernel

theorem step4381 : Forces 13 101 7 [1,0,2,0,0,0,0,0,3,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step4382 : Forces 13 101 7 [1,6,2,0,0,0,0,0,3,0,5,4] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step4383 : Forces 13 101 7 [1,0,2,6,0,0,0,0,3,0,5,4] [] Required := by
  refine priced 10000 [(426,p 0x64c524ba69a2314818a3162882),(212,p 0x64c524ba69a2314818a3162082),(213,p 0x64c5249a699e294814a3122082),(426,p 0x64c5249a689e294814a3121882),(212,p 0xc96a49344f18a50e1882),(213,p 0x113cd14a50e1882)] ?_
  decide +kernel

theorem step4384 : Forces 13 101 7 [1,0,2,0,6,0,0,0,3,0,5,4] [] Required := by
  refine priced 9999 [(238,p 0x64c524cae992628f1c831a3082),(286,p 0x64c524caa992628d1883162882),(95,p 0x64c524ba6990628d1883162882),(571,p 0x64c5249a678e628b1483121882),(334,p 0x14a5113cd18c50e1882),(95,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step4385 : Forces 13 101 7 [1,0,2,0,0,6,0,0,3,0,5,4] [] Required := by
  refine priced 16 [(2,p 0x64c524aa649cc3cd1883122082),(1,p 0x54a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step4386 : Forces 13 101 7 [1,0,2,0,0,0,6,0,3,0,5,4] [] Required := by
  refine priced 10000 [(300,p 0x64c524c9683934cf1c831a2882),(773,p 0x64c52499283933cb1483122082),(215,p 0x64c524992838f3cb1483122082),(85,p 0x64c524992838f3c910830e1882),(258,p 0x294a10840d14a50e1882),(343,p 0x294a)] ?_
  decide +kernel

theorem step4387 : Forces 13 101 7 [1,0,2,0,0,0,0,6,3,0,5,4] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step4388 : Forces 13 101 7 [1,0,2,0,0,0,0,0,3,6,5,4] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step1538 : Forces 13 101 6 [1,0,2,0,0,0,0,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step4381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4382⟩, True.intro⟩, step4383⟩, step4384⟩, step4385⟩, step4386⟩, step4387⟩, True.intro⟩, step4388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419 : Forces 13 101 5 [1,0,2,0,0,0,0,0,3,0,0,4] [] Required := by
  refine splitGap ?_ step1530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1531⟩, True.intro⟩, step1532⟩, step1533⟩, step1534⟩, step1535⟩, step1536⟩, True.intro⟩, step1537⟩, step1538⟩, True.intro⟩
  decide +kernel

theorem step88 : Forces 13 101 4 [1,0,2,0,0,0,0,0,3,0,0,0] [] Required := by
  refine splitGap ?_ step410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step411⟩, True.intro⟩, step412⟩, step413⟩, step414⟩, step415⟩, step416⟩, True.intro⟩, step417⟩, step418⟩, step419⟩
  decide +kernel

theorem step89 : Forces 13 101 4 [1,0,2,0,0,0,0,0,0,3,0,0] [] Required := by
  refine priced 10000 [(48,p 0xcb262d46595d54d120831a3082),(104,p 0xcb262d46595d54cf1c831a3082),(48,p 0xcb262d46595d544f1c831a3082),(19,p 0xcb262d46595d144f1c83162882),(200,p 0xcb262d46595d144d1883162882),(200,p 0xcb262d465955144d1883162882),(19,p 0xcb262d465755144d1883162882),(19,p 0xcb262d46574513cd1483162882),(57,p 0xcb262d46574513cb1483122082),(38,p 0xcb262d46554513cb1483122082),(19,p 0xcb262d455545134b1483122082),(915,p 0xcb262d455144f34910830e1882)] ?_
  decide +kernel

theorem step420 : Forces 13 101 5 [1,0,2,0,0,0,0,0,0,0,3,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f1483162882),(1,p 0xc98c5996534d13cd1083122082),(1,p 0x3263166534d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step421 : Forces 13 101 5 [1,4,2,0,0,0,0,0,0,0,3,0] [] Required := by
  refine priced 9999 [(96,p 0x64c62ccb2baa9a278c41862083102),(385,p 0x64c62ccb2aa689e68a41852082902),(384,p 0x64c62ccae9a689e58841842082102),(289,p 0x64c62ccaa9a289e58841842082102),(384,p 0x64c62ccaa9a279a58841842082102),(1026,p 0x19318b2a9a679a294a),(353,p 0x318c2a9a279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step422 : Forces 13 101 5 [1,0,2,4,0,0,0,0,0,0,3,0] [] Required := by
  refine priced 10004 [(198,p 0x64c62ccb2cb2ba2414820a31a3082),(39,p 0x64c62ccb2cae99e39481ca3162882),(237,p 0x64c62ccb2baa89e314818a3162882),(40,p 0x64c62ccb2ba689e314818a3122082),(277,p 0x64c62ccb29a689e314814a3122082),(39,p 0x64c62ccb29a689a314814a3122082),(296,p 0x64c62ccaa9a289a294814a3122082),(317,p 0x3263166554d144d14a4122082)] ?_
  decide +kernel

end Pure13L101
