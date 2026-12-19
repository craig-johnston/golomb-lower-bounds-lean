import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1539 : Forces 13 101 6 [1,0,2,0,4,0,0,0,0,0,3,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f1483162882),(1,p 0x64c62ccb29a688e628d1083122082),(1,p 0x19318b329a689e318a14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1540 : Forces 13 101 6 [1,5,2,0,4,0,0,0,0,0,3,0] [] Required := by
  refine priced 10001 [(82,p 0x3263166596574c931478e41862083102),(656,p 0x3263166595d54c831468c41852082902),(246,p 0xc98c5995d344f1cc5162906),(327,p 0xc98c59955344f1cc5162906),(328,p 0x19318b2e9a289a318a),(82,p 0xc98c5894a439ce)] ?_
  decide +kernel

theorem step1541 : Forces 13 101 6 [1,0,2,5,4,0,0,0,0,0,3,0] [] Required := by
  refine priced 18 [(1,p 0x19318b32cb29a6418a1cc4162882),(1,p 0x19318b32ca69a2398a18c4122082),(1,p 0xc98c5994d344f18c50e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1542 : Forces 13 101 6 [1,0,2,0,4,5,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(586,p 0x32631665965324e612728f18831a3082),(34,p 0x3263166595d120e610728d10830e1882),(368,p 0xc98c5995d344839841ca18840e1882),(226,p 0xc98c5995d344739839ca14840e1882),(118,p 0xc98c5995d33c739839ca14840e1882),(226,p 0x64c62cca699e39cc14840e1882),(17,p 0xc98c5974d11ce70a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1543 : Forces 13 101 6 [1,0,2,0,4,0,5,0,0,0,3,0] [] Required := by
  refine priced 16 [(1,p 0x3263166594c941c890628b1483122082),(1,p 0x3263166574c941c88e628b1483122082),(1,p 0x3263166574c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step1544 : Forces 13 101 6 [1,0,2,0,4,0,0,5,0,0,3,0] [] Required := by
  refine priced 10000 [(597,p 0x32631665931282a990628d1883162882),(149,p 0x326316659312826990628d1883162882),(75,p 0x32631665325282688e628b1483122082),(373,p 0x32631665325282288c628b10830e1882),(75,p 0x32631665325282278c628b10830e1882),(373,p 0x32631665325282278c628910830e1882),(74,p 0x19318b12949118c60e1882)] ?_
  decide +kernel

theorem step1545 : Forces 13 101 6 [1,0,2,0,4,0,0,0,5,0,3,0] [] Required := by
  refine priced 10002 [(156,p 0x32631664c524caa992628d1883162882),(16,p 0x32631664c524ca6990628d1883162882),(297,p 0x32631664c524ba6990628d1883162882),(578,p 0x32631664c524aa698e628d1483122082),(109,p 0x32631664c5249a678e628b1483122082),(203,p 0x32631664c5249a678e628b10830e1882),(329,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step1546 : Forces 13 101 6 [1,0,2,0,4,0,0,0,0,5,3,0] [] Required := by
  refine priced 10001 [(82,p 0x326316318a32cae992628f1c831a3082),(656,p 0x326316318a32baa990628d1883162882),(246,p 0x326316318a2e9a278e628b14830e1882),(327,p 0x326316318a2a9a278e628b14830e1882),(328,p 0x3263164d144d18c50e1882),(82,p 0x64c62c4a521ce70e1882)] ?_
  decide +kernel

theorem step4389 : Forces 13 101 7 [1,0,2,0,4,0,0,0,0,0,3,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4390 : Forces 13 101 7 [1,6,2,0,4,0,0,0,0,0,3,5] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step4391 : Forces 13 101 7 [1,0,2,6,4,0,0,0,0,0,3,5] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step4392 : Forces 13 101 7 [1,0,2,0,4,6,0,0,0,0,3,5] [] Required := by
  refine priced 10002 [(667,p 0x65965524e612728f1c831a3082),(166,p 0x65955120e610728b14830e1882),(167,p 0x6554d11ce60e1882),(500,p 0x194d11ce70e1882)] ?_
  decide +kernel

theorem step11100 : Forces 13 101 8 [1,0,2,0,4,0,6,0,0,0,3,5] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11101 : Forces 13 101 8 [1,7,2,0,4,0,6,0,0,0,3,5] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11102 : Forces 13 101 8 [1,0,2,7,4,0,6,0,0,0,3,5] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step11103 : Forces 13 101 8 [1,0,2,0,4,7,6,0,0,0,3,5] [] Required := by
  refine priced 10002 [(129,p 0x32cb2620e310618829120831e3882),(355,p 0x32cae520e250612828f1c831a3082),(677,p 0x195d3210710830b14830e1882),(549,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step11104 : Forces 13 101 8 [1,0,2,0,4,0,6,7,0,0,3,5] [] Required := by
  refine priced 10000 [(312,p 0x32c96940a49c890628b1483162882),(313,p 0x32c94940949c890628b1483162882),(1250,p 0x32a92940949c88e628b14830e1882)] ?_
  decide +kernel

theorem step11105 : Forces 13 101 8 [1,0,2,0,4,0,6,0,7,0,3,5] [] Required := by
  refine priced 10002 [(385,p 0x32629264b41c992628f1c831a3082),(1153,p 0x325a924c941c78e628b14830e1882),(385,p 0x21080e1882)] ?_
  decide +kernel

theorem step11106 : Forces 13 101 8 [1,0,2,0,4,0,6,0,0,7,3,5] [] Required := by
  refine priced 10000 [(577,p 0x1964b41c890628d1883162882),(192,p 0x194c841c78e628b14830e1882),(769,p 0x154c841c78e628b10830e1882),(385,p 0x1344841c78e628b10830e1882)] ?_
  decide +kernel

theorem step4393 : Forces 13 101 7 [1,0,2,0,4,0,6,0,0,0,3,5] [] Required := by
  refine splitGap ?_ step11100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11101⟩, True.intro⟩, step11102⟩, True.intro⟩, step11103⟩, True.intro⟩, step11104⟩, step11105⟩, step11106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4394 : Forces 13 101 7 [1,0,2,0,4,0,0,6,0,0,3,5] [] Required := by
  refine priced 10001 [(417,p 0x65931282a990628d1883162882),(416,p 0x6592d2826890628d1883162882),(417,p 0x65525282688e628b14830e1882),(417,p 0x2e4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4395 : Forces 13 101 7 [1,0,2,0,4,0,0,0,6,0,3,5] [] Required := by
  refine priced 9999 [(238,p 0x64c524cae992628f1c831a3082),(286,p 0x64c524caa992628d1883162882),(95,p 0x64c524ba6990628d1883162882),(571,p 0x64c5249a678e628b1483121882),(334,p 0x14a5113cd18c50e1882),(95,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step4396 : Forces 13 101 7 [1,0,2,0,4,0,0,0,0,6,3,5] [] Required := by
  refine priced 10004 [(417,p 0x32cae890628d1883162882),(139,p 0x32ca6890628d1883162882),(555,p 0x2e9a288e628b14830e1882),(556,p 0x2a9a278e628b14830e1882),(277,p 0x4d13cd18c50e1882)] ?_
  decide +kernel

theorem step1547 : Forces 13 101 6 [1,0,2,0,4,0,0,0,0,0,3,5] [] Required := by
  refine splitGap ?_ step4389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4390⟩, True.intro⟩, step4391⟩, True.intro⟩, step4392⟩, step4393⟩, step4394⟩, step4395⟩, step4396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423 : Forces 13 101 5 [1,0,2,0,4,0,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step1539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1540⟩, True.intro⟩, step1541⟩, True.intro⟩, step1542⟩, step1543⟩, step1544⟩, step1545⟩, step1546⟩, True.intro⟩, step1547⟩
  decide +kernel

theorem step424 : Forces 13 101 5 [1,0,2,0,0,4,0,0,0,0,3,0] [] Required := by
  refine priced 10000 [(106,p 0x64c62ccb2ba649cc44d1883162882),(532,p 0x64c62ccb2ba649cc44d1883122082),(213,p 0x64c62ccb2aa649cc3cd1883122082),(213,p 0x64c62ccb29a641cc3cd1883122082),(425,p 0x64c62cca69a239cc34910830e1882),(426,p 0x19318b2e9a278e730d10840e1882)] ?_
  decide +kernel

theorem step425 : Forces 13 101 5 [1,0,2,0,0,0,4,0,0,0,3,0] [] Required := by
  refine priced 10 [(1,p 0x64c62ccb299283913cb1483122082),(1,p 0x64c62ccaa99283913cb14830e1882)] ?_
  decide +kernel

theorem step426 : Forces 13 101 5 [1,0,2,0,0,0,0,4,0,0,3,0] [] Required := by
  refine priced 10002 [(411,p 0x64c62ccb2625055344d1883162882),(222,p 0x64c62ccb262504d344d1883162882),(126,p 0x64c62ccb25a504d144d1483162882),(159,p 0x64c62ccae52504d144b1483162882),(601,p 0x64c62cca64a5045134910830e1882),(32,p 0x64c62cca64a5044d2c910830e1882),(31,p 0x19318b2a4a5244d14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step427 : Forces 13 101 5 [1,0,2,0,0,0,0,0,4,0,3,0] [] Required := by
  refine priced 10000 [(161,p 0x64c62cc98a4995d54cf1c831a3082),(323,p 0x64c62cc98a4994d344d1883162882),(161,p 0x64c62cc98a4974d33cd1883122082),(484,p 0x64c62cc98a4934d13cb1483122082),(161,p 0x64c62cc98a4934cf3c910830e1882),(162,p 0xc98c5913cd14a50e1882),(161,p 0x3263163cd14a50e1882)] ?_
  decide +kernel

theorem step428 : Forces 13 101 5 [1,0,2,0,0,0,0,0,0,4,3,0] [] Required := by
  refine priced 10000 [(48,p 0x64c62c63146595d54d120831a3082),(104,p 0x64c62c63146595d54cf1c831a3082),(48,p 0x64c62c63146595d544f1c831a3082),(19,p 0x64c62c63146595d144f1c83162882),(200,p 0x64c62c63146595d144d1883162882),(200,p 0x64c62c631465955144d1883162882),(19,p 0x64c62c631465755144d1883162882),(19,p 0x64c62c63146574513cd1483162882),(57,p 0x64c62c63146574513cb1483122082),(38,p 0x64c62c63146554513cb1483122082),(19,p 0x64c62c631455545134b1483122082),(915,p 0x64c62c631455144f34910830e1882)] ?_
  decide +kernel

theorem step1548 : Forces 13 101 6 [1,0,2,0,0,0,0,0,0,0,3,4] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step1549 : Forces 13 101 6 [1,5,2,0,0,0,0,0,0,0,3,4] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step1550 : Forces 13 101 6 [1,0,2,5,0,0,0,0,0,0,3,4] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

end Pure13L101
