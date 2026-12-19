import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1142 : Forces 13 101 5 [2,0,1,0,0,0,0,0,0,0,3,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f1483162882),(1,p 0xc98c5996534d13cd1083122082),(1,p 0x3263166534d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1143 : Forces 13 101 5 [2,4,1,0,0,0,0,0,0,0,3,0] [] Required := by
  refine priced 9999 [(96,p 0x64c62ccb2baa9a278c41862083102),(385,p 0x64c62ccb2aa689e68a41852082902),(384,p 0x64c62ccae9a689e58841842082102),(289,p 0x64c62ccaa9a289e58841842082102),(384,p 0x64c62ccaa9a279a58841842082102),(1026,p 0x19318b2a9a679a294a),(353,p 0x318c2a9a279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step1144 : Forces 13 101 5 [2,0,1,4,0,0,0,0,0,0,3,0] [] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca69a2394814a3162882),(1,p 0x3263166594d344f18a4122082),(1,p 0x3263166534d13cd14a40e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1145 : Forces 13 101 5 [2,0,1,0,4,0,0,0,0,0,3,0] [] Required := by
  refine priced 10001 [(82,p 0x64c62ccb2cae992628f1c831a3082),(656,p 0x64c62ccb2baa990628d1883162882),(246,p 0x64c62ccae9a278e628b14830e1882),(327,p 0x64c62ccaa9a278e628b14830e1882),(328,p 0xc98c5974d144d18c50e1882),(82,p 0x64c62c4a521ce70e1882)] ?_
  decide +kernel

theorem step1146 : Forces 13 101 5 [2,0,1,0,0,4,0,0,0,0,3,0] [] Required := by
  refine priced 10 [(1,p 0x64c62ccb2ba649cc44d1883122082),(1,p 0x64c62cba689e39cc34910830e1882)] ?_
  decide +kernel

theorem step1147 : Forces 13 101 5 [2,0,1,0,0,0,4,0,0,0,3,0] [] Required := by
  refine priced 16 [(1,p 0x64c62ccb2992839144b1483122082),(1,p 0x64c62ccae99283913cb1483122082),(1,p 0x64c62ccae99283913cb14830e1882)] ?_
  decide +kernel

theorem step1148 : Forces 13 101 5 [2,0,1,0,0,0,0,4,0,0,3,0] [] Required := by
  refine priced 10000 [(597,p 0x64c62ccb2625055344d1883162882),(149,p 0x64c62ccb262504d344d1883162882),(75,p 0x64c62cca64a504d13cb1483122082),(373,p 0x64c62cca64a5045134b10830e1882),(75,p 0x64c62cca64a5044f34b10830e1882),(373,p 0x64c62cca64a5044f34910830e1882),(74,p 0x64c62c4a5244d14a50e1882)] ?_
  decide +kernel

theorem step1149 : Forces 13 101 5 [2,0,1,0,0,0,0,0,4,0,3,0] [] Required := by
  refine priced 10002 [(156,p 0x64c62cc98a4995534cd1883162882),(16,p 0x64c62cc98a4994d344d1883162882),(297,p 0x64c62cc98a4974d344d1883162882),(578,p 0x64c62cc98a4954d33cd1483122082),(109,p 0x64c62cc98a4934cf3cb1483122082),(203,p 0x64c62cc98a4934cf3cb10830e1882),(329,p 0x3263163cd14a50e1882)] ?_
  decide +kernel

theorem step1150 : Forces 13 101 5 [2,0,1,0,0,0,0,0,0,4,3,0] [] Required := by
  refine priced 10000 [(48,p 0x64c62c63146595d54d120831a3082),(104,p 0x64c62c63146595d54cf1c831a3082),(48,p 0x64c62c63146595d544f1c831a3082),(19,p 0x64c62c63146595d144f1c83162882),(200,p 0x64c62c63146595d144d1883162882),(200,p 0x64c62c631465955144d1883162882),(19,p 0x64c62c631465755144d1883162882),(19,p 0x64c62c63146574513cd1483162882),(57,p 0x64c62c63146574513cb1483122082),(38,p 0x64c62c63146554513cb1483122082),(19,p 0x64c62c631455545134b1483122082),(915,p 0x64c62c631455144f34910830e1882)] ?_
  decide +kernel

theorem step3554 : Forces 13 101 6 [2,0,1,0,0,0,0,0,0,0,3,4] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step3555 : Forces 13 101 6 [2,5,1,0,0,0,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step3556 : Forces 13 101 6 [2,0,1,5,0,0,0,0,0,0,3,4] [] Required := by
  refine priced 10002 [(333,p 0xcb2caa9a239481ca3162882),(223,p 0xcb2aa689e314818a3122082),(222,p 0xcb29a689a314818a3122082),(444,p 0xcb29a689a294814a3122082),(111,p 0xcaa9a289a294814a3122082),(223,p 0xca69a289a294814a3122082),(333,p 0x89e318c)] ?_
  decide +kernel

theorem step9341 : Forces 13 101 7 [2,0,1,0,5,0,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9342 : Forces 13 101 7 [2,6,1,0,5,0,0,0,0,0,3,4] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9343 : Forces 13 101 7 [2,0,1,6,5,0,0,0,0,0,3,4] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9344 : Forces 13 101 7 [2,0,1,0,5,6,0,0,0,0,3,4] [] Required := by
  refine priced 10000 [(385,p 0x65965524e612728f1c831a3082),(384,p 0x6595d324e610728d1883162882),(385,p 0x6574d11ce60e728910830e1882),(384,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step9345 : Forces 13 101 7 [2,0,1,0,5,0,6,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x6574c941c88e628b1483122082),(1,p 0x6574c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step9346 : Forces 13 101 7 [2,0,1,0,5,0,0,6,0,0,3,4] [] Required := by
  refine priced 10000 [(278,p 0x65931282a992628d1883162882),(278,p 0x659312826990628d1883162882),(277,p 0x6592d2826890628d1883162882),(834,p 0x65325282278c628910830e1882),(555,p 0x39ce)] ?_
  decide +kernel

theorem step9347 : Forces 13 101 7 [2,0,1,0,5,0,0,0,6,0,3,4] [] Required := by
  refine priced 50 [(1,p 0x64c524ca6992628d1883162882),(2,p 0x64c524ba6990628d1883162882),(4,p 0x64c5249a688e628b1483121882),(1,p 0x14a5113cd18c50e1882)] ?_
  decide +kernel

theorem step9348 : Forces 13 101 7 [2,0,1,0,5,0,0,0,0,6,3,4] [] Required := by
  refine priced 10001 [(278,p 0x32caa890628f1883162882),(1111,p 0x329a278e628b14830e1882),(833,p 0x2a8a278c628b10830e1882),(556,p 0x89e318c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step3557 : Forces 13 101 6 [2,0,1,0,5,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step9341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9342⟩, True.intro⟩, step9343⟩, True.intro⟩, step9344⟩, step9345⟩, step9346⟩, step9347⟩, step9348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3558 : Forces 13 101 6 [2,0,1,0,0,5,0,0,0,0,3,4] [] Required := by
  refine priced 10001 [(769,p 0xcb2ba649cc44d1883162082),(257,p 0xcb29a641cc3cb1483122082),(256,p 0xcaa9a239cc3c910830e1882),(256,p 0xca69a239cc34910830e1882),(257,p 0xba689e39cc34910830e1882)] ?_
  decide +kernel

theorem step3559 : Forces 13 101 6 [2,0,1,0,0,0,5,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xcb299283913cb1483122082),(1,p 0xcaa99283913cb14830e1882)] ?_
  decide +kernel

theorem step3560 : Forces 13 101 6 [2,0,1,0,0,0,0,5,0,0,3,4] [] Required := by
  refine priced 10002 [(411,p 0xcb2625055344d1883162882),(222,p 0xcb262504d344d1883162882),(126,p 0xcb25a504d144d1483162882),(159,p 0xcae52504d144b1483162882),(601,p 0xca64a5045134910830e1882),(32,p 0xca64a5044d2c910830e1882),(31,p 0x2a4a5244d14a50e1882)] ?_
  decide +kernel

theorem step3561 : Forces 13 101 6 [2,0,1,0,0,0,0,0,5,0,3,4] [] Required := by
  refine priced 10000 [(426,p 0xc98a4974d344d1883162882),(212,p 0xc98a4974d344d1883162082),(213,p 0xc98a4934d33cb1483122082),(426,p 0xc98a4934d13cb1483121882),(212,p 0xc96a49344f34910830e1882),(213,p 0x113cd14a50e1882)] ?_
  decide +kernel

theorem step3562 : Forces 13 101 6 [2,0,1,0,0,0,0,0,0,5,3,4] [] Required := by
  refine priced 10000 [(48,p 0x6595d54d120831a3082),(104,p 0x6595d54cf1c831a3082),(48,p 0x6595d544f1c831a3082),(19,p 0x6595d144f1c83162882),(200,p 0x6595d144d1883162882),(200,p 0x65955144d1883162882),(19,p 0x65755144d1883162882),(19,p 0x6574513cd1483162882),(57,p 0x6574513cb1483122082),(38,p 0x6554513cb1483122082),(19,p 0x55545134b1483122082),(915,p 0x55144f34910830e1882)] ?_
  decide +kernel

theorem step1151 : Forces 13 101 5 [2,0,1,0,0,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step3554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3555⟩, True.intro⟩, step3556⟩, step3557⟩, step3558⟩, step3559⟩, step3560⟩, step3561⟩, step3562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267 : Forces 13 101 4 [2,0,1,0,0,0,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step1142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1143⟩, True.intro⟩, step1144⟩, step1145⟩, step1146⟩, step1147⟩, step1148⟩, step1149⟩, step1150⟩, True.intro⟩, step1151⟩
  decide +kernel

theorem step1152 : Forces 13 101 5 [2,0,1,0,0,0,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594d344f1483162882),(1,p 0x6596534d13cd1083122082),(1,p 0x196534d13cd14840e1882)] ?_
  decide +kernel

theorem step1153 : Forces 13 101 5 [2,4,1,0,0,0,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(161,p 0x32cb2aaa9a268c41862083102),(323,p 0x32cb2aa689e68a41852082902),(322,p 0x32caaaa689e58a41842082102),(162,p 0x32caa9a279a48841842082102),(645,p 0x32baa9a279a48841842082102),(1613,p 0xcaa9a279a294a),(645,p 0x2a9a279a294a)] ?_
  decide +kernel

theorem step1154 : Forces 13 101 5 [2,0,1,4,0,0,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x32cb2caa9a241481ca3162882),(90,p 0x32cb2aa689e39481ca3162882),(18,p 0x32cb2aa689e314818a3122082),(788,p 0x32cb2aa689a314818a3122082),(90,p 0x32cb29a689a314818a3122082),(18,p 0x32caa9a689a314818a3122082),(376,p 0x32ca69a6896294814a3122082),(18,p 0x32ca68a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step3563 : Forces 13 101 6 [2,0,1,0,4,0,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step3564 : Forces 13 101 6 [2,5,1,0,4,0,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(139,p 0x196596554c831478c41862083102),(139,p 0x196595554c831478c41862082902),(416,p 0x1965955544831468a41852082902),(278,p 0x196554d13c631448841842082102),(1667,p 0x6554d13c63182108),(555,p 0x32aa689e318c),(834,p 0xaa689e318c)] ?_
  decide +kernel

theorem step3565 : Forces 13 101 6 [2,0,1,5,4,0,0,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

theorem step3566 : Forces 13 101 6 [2,0,1,0,4,5,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(667,p 0x1965965524e612728f1c831a3082),(166,p 0x1965955120e610728b14830e1882),(167,p 0x196554d11ce60e1882),(500,p 0x6594d11ce70e1882)] ?_
  decide +kernel

theorem step3567 : Forces 13 101 6 [2,0,1,0,4,0,5,0,0,0,0,3] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step3568 : Forces 13 101 6 [2,0,1,0,4,0,0,5,0,0,0,3] [] Required := by
  refine priced 10000 [(417,p 0x1965931282a990628d1883162882),(277,p 0x1965931282a890628d1883162882),(139,p 0x1965729282a890628d1883162882),(417,p 0x1965525282288e628b14830e1882),(417,p 0xcaa4a5244d18c50e1882)] ?_
  decide +kernel

theorem step3569 : Forces 13 101 6 [2,0,1,0,4,0,0,0,5,0,0,3] [] Required := by
  refine priced 9999 [(238,p 0x1964c524cae992628f1c831a3082),(286,p 0x1964c524caa992628d1883162882),(95,p 0x1964c524ba6990628d1883162882),(571,p 0x1964c5249a678e628b1483121882),(334,p 0xc94a5113cd18c50e1882),(95,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step3570 : Forces 13 101 6 [2,0,1,0,4,0,0,0,0,5,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a32caea92629120831a3082),(104,p 0x19316a32caea92628f1c831a3082),(48,p 0x19316a32caea90628f1c831a3082),(19,p 0x19316a32cae890628f1c83162882),(200,p 0x19316a32cae890628d1883162882),(200,p 0x19316a32caa890628d1883162882),(19,p 0x19316a32baa890628d1883162882),(19,p 0x19316a32ba288e628d1483162882),(57,p 0x19316a32ba288e628b1483122082),(38,p 0x19316a32aa288e628b1483122082),(19,p 0x19316a2aaa288c628b1483122082),(915,p 0x19316a2a8a278c628910830e1882)] ?_
  decide +kernel

theorem step9349 : Forces 13 101 7 [2,0,1,0,4,0,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9350 : Forces 13 101 7 [2,6,1,0,4,0,0,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9351 : Forces 13 101 7 [2,0,1,6,4,0,0,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step9352 : Forces 13 101 7 [2,0,1,0,4,6,0,0,0,0,5,3] [] Required := by
  refine priced 10000 [(385,p 0x65965524e612728f1c831a3082),(384,p 0x6595d324e610728d1883162882),(385,p 0x6574d11ce60e728910830e1882),(384,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step20911 : Forces 13 101 8 [2,0,1,0,4,0,6,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step20912 : Forces 13 101 8 [2,7,1,0,4,0,6,0,0,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20913 : Forces 13 101 8 [2,0,1,7,4,0,6,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step20914 : Forces 13 101 8 [2,0,1,0,4,7,6,0,0,0,5,3] [] Required := by
  refine priced 10000 [(294,p 0x32cb2620e310618829120831e3882),(1177,p 0xcaa990838b14830e1882),(441,p 0x25290e1882)] ?_
  decide +kernel

theorem step20915 : Forces 13 101 8 [2,0,1,0,4,0,6,7,0,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x32c94940949c890628b1483162082),(1,p 0x32a92940949c88e628b14830e1882)] ?_
  decide +kernel

theorem step20916 : Forces 13 101 8 [2,0,1,0,4,0,6,0,7,0,5,3] [] Required := by
  refine priced 10000 [(94,p 0x32629264b41c992628f1c831a3082),(189,p 0x32629264b41c992628f1c83162882),(94,p 0x3262925ca41c992628f1c83162882),(378,p 0x3262924c941c88e628b1483122082),(754,p 0x325a924c941c78e628b14830e1882),(378,p 0x421018c60e1882)] ?_
  decide +kernel

theorem step20917 : Forces 13 101 8 [2,0,1,0,4,0,6,0,0,7,5,3] [] Required := by
  refine priced 10002 [(513,p 0x1964b41c890628d1883162882),(128,p 0x1954941c88e628b14830e1882),(385,p 0x174c841c88e628b14830e1882),(128,p 0x174c841c78e628b14830e1882),(577,p 0x1544841c78e628b14830e1882),(256,p 0x26890838d18c50e1882)] ?_
  decide +kernel

theorem step9353 : Forces 13 101 7 [2,0,1,0,4,0,6,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step20911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20912⟩, True.intro⟩, step20913⟩, True.intro⟩, step20914⟩, True.intro⟩, step20915⟩, step20916⟩, step20917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20918 : Forces 13 101 8 [2,0,1,0,4,0,0,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step20919 : Forces 13 101 8 [2,7,1,0,4,0,0,6,0,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20920 : Forces 13 101 8 [2,0,1,7,4,0,0,6,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step20921 : Forces 13 101 8 [2,0,1,0,4,7,0,6,0,0,5,3] [] Required := by
  refine priced 10003 [(635,p 0x32c98941524e610728d1883162882),(159,p 0x32c98941320e610728d1883162082),(476,p 0x32992941120e60e728b14830e1882),(159,p 0x194c94a088e730910830e1882),(317,p 0x2a4a521ce70e1882)] ?_
  decide +kernel

theorem step20922 : Forces 13 101 8 [2,0,1,0,4,0,7,6,0,0,5,3] [] Required := by
  refine priced 10002 [(521,p 0x32c98940a49c890628d1883162882),(104,p 0x32c94940949c890628d1883162882),(938,p 0x32a92940949c88e628b14830e1882),(312,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step20923 : Forces 13 101 8 [2,0,1,0,4,0,0,6,7,0,5,3] [] Required := by
  refine priced 10000 [(333,p 0x32629231482a990628f1883162882),(334,p 0x32629231482a990628d1883162882),(333,p 0x326292314826990628d1483162882),(333,p 0x529444f18c50e1882)] ?_
  decide +kernel

theorem step20924 : Forces 13 101 8 [2,0,1,0,4,0,0,6,0,7,5,3] [] Required := by
  refine priced 10004 [(156,p 0x1931282a990628d1883162882),(782,p 0x1931282a890628d1883162882),(156,p 0x15252822890628b14830e1882),(469,p 0x44f18c50e1882)] ?_
  decide +kernel

theorem step9354 : Forces 13 101 7 [2,0,1,0,4,0,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step20918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20919⟩, True.intro⟩, step20920⟩, True.intro⟩, step20921⟩, step20922⟩, True.intro⟩, step20923⟩, step20924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9355 : Forces 13 101 7 [2,0,1,0,4,0,0,0,6,0,5,3] [] Required := by
  refine priced 10003 [(307,p 0x64c524cae992628f1c831a3082),(289,p 0x64c524caa990628d1883162882),(72,p 0x64c5249a688e628b1483121882),(433,p 0x64c5249a678e628b1483121882),(72,p 0x64c5249a678e628b14830e1882),(271,p 0x14a5113cd18c50e1882),(181,p 0x44f18c60e1882)] ?_
  decide +kernel

theorem step9356 : Forces 13 101 7 [2,0,1,0,4,0,0,0,0,6,5,3] [] Required := by
  refine priced 10002 [(417,p 0x32caa890628d1883162882),(208,p 0x32aa288e628d14830e1882),(417,p 0x32aa288e628b14830e1882),(1041,p 0x2a8a278c628b10830e1882),(209,p 0x89e318c),(208,p 0x2239ce),(208,p 0x4210)] ?_
  decide +kernel

theorem step3571 : Forces 13 101 6 [2,0,1,0,4,0,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step9349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9350⟩, True.intro⟩, step9351⟩, True.intro⟩, step9352⟩, step9353⟩, step9354⟩, step9355⟩, step9356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1155 : Forces 13 101 5 [2,0,1,0,4,0,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step3563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3564⟩, True.intro⟩, step3565⟩, True.intro⟩, step3566⟩, step3567⟩, step3568⟩, step3569⟩, step3570⟩, step3571⟩, True.intro⟩
  decide +kernel

theorem step3572 : Forces 13 101 6 [2,0,1,0,0,4,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step3573 : Forces 13 101 6 [2,5,1,0,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 9998 [(139,p 0x1965965524e62278c41862083102),(139,p 0x1965955524e62278c41862082902),(416,p 0x1965955520e62268a41852082902),(278,p 0x196554d11ce61a48841842082102),(1667,p 0x6554d11ce7162108),(555,p 0x1955344739c294a),(834,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step3574 : Forces 13 101 6 [2,0,1,5,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 10003 [(198,p 0x196596592ce622414820a31a3082),(39,p 0x1965965724e61e39481ca3162882),(237,p 0x196595d520e61e314818a3162882),(40,p 0x196595d320e61e314818a3122082),(277,p 0x196594d320e61e314814a3122082),(39,p 0x196594d320e61a314814a3122082),(296,p 0x196554d120e61a294814a3122082),(317,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step3575 : Forces 13 101 6 [2,0,1,0,5,4,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(667,p 0x1965965524e612728f1c831a3082),(166,p 0x1965955120e610728b14830e1882),(167,p 0x196554d11ce60e1882),(500,p 0x6594d11ce70e1882)] ?_
  decide +kernel

theorem step3576 : Forces 13 101 6 [2,0,1,0,0,4,5,0,0,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x196594c941c4a0c3cd1883122082),(1,p 0x196554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step3577 : Forces 13 101 6 [2,0,1,0,0,4,0,5,0,0,0,3] [] Required := by
  refine priced 10001 [(278,p 0x1965931282649cc44d18831a3082),(555,p 0x1965931282649cc44d1883162082),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step3578 : Forces 13 101 6 [2,0,1,0,0,4,0,0,5,0,0,3] [] Required := by
  refine priced 10000 [(357,p 0x1964c524cae51cc4cf1c831a3082),(357,p 0x1964c524aa649cc3cd1883122082),(357,p 0x195ca5249a239cc34910830e1882),(715,p 0x195ca52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step3579 : Forces 13 101 6 [2,0,1,0,0,4,0,0,0,5,0,3] [] Required := by
  refine priced 10000 [(310,p 0x19316a32caa51cc44f18831a3082),(44,p 0x19316a32caa51cc44f1883162882),(177,p 0x19316a32caa49cc44d1883122082),(265,p 0x19316a32ba241cc44d1883122082),(974,p 0x19316a2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step9357 : Forces 13 101 7 [2,0,1,0,0,4,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step9358 : Forces 13 101 7 [2,6,1,0,0,4,0,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9359 : Forces 13 101 7 [2,0,1,6,0,4,0,0,0,0,5,3] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step9360 : Forces 13 101 7 [2,0,1,0,6,4,0,0,0,0,5,3] [] Required := by
  refine priced 10000 [(385,p 0x65965524e612728f1c831a3082),(384,p 0x6595d324e610728d1883162882),(385,p 0x6574d11ce60e728910830e1882),(384,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step9361 : Forces 13 101 7 [2,0,1,0,0,4,6,0,0,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d1883122082),(1,p 0x6594c941c420c3cd1083122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step9362 : Forces 13 101 7 [2,0,1,0,0,4,0,6,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x65931282649cc44d18831a3082),(416,p 0x65929282649cc44d1883122082),(834,p 0x65525282241cc34910830e1882)] ?_
  decide +kernel

theorem step9363 : Forces 13 101 7 [2,0,1,0,0,4,0,0,6,0,5,3] [] Required := by
  refine priced 10000 [(238,p 0x64c524ca649cc44d1883122082),(952,p 0x64c524aa649cc3cd1883122082),(239,p 0x5ca52499e39cc34910830e1882),(476,p 0xa52889e39cc18a50e1882)] ?_
  decide +kernel

theorem step9364 : Forces 13 101 7 [2,0,1,0,0,4,0,0,0,6,5,3] [] Required := by
  refine priced 10000 [(294,p 0x32ca641cc44d1883122082),(294,p 0x32ba241cc44d1883122082),(294,p 0x32aa241cc3cd1483122082),(294,p 0x32aa241cc3cd14830e1882),(589,p 0x2a8a241cc34910830e1882),(294,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step3580 : Forces 13 101 6 [2,0,1,0,0,4,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step9357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9358⟩, True.intro⟩, step9359⟩, step9360⟩, True.intro⟩, step9361⟩, step9362⟩, step9363⟩, step9364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1156 : Forces 13 101 5 [2,0,1,0,0,4,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step3572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3573⟩, True.intro⟩, step3574⟩, step3575⟩, True.intro⟩, step3576⟩, step3577⟩, step3578⟩, step3579⟩, step3580⟩, True.intro⟩
  decide +kernel

theorem step1157 : Forces 13 101 5 [2,0,1,0,0,0,4,0,0,0,0,3] [] Required := by
  refine priced 5 [(1,p 0x32cae99283913cb1483121882)] ?_
  decide +kernel

theorem step1158 : Forces 13 101 5 [2,0,1,0,0,0,0,4,0,0,0,3] [] Required := by
  refine priced 10003 [(27,p 0x32cb262506574d120831a3082),(595,p 0x32cb2625055344d1883162882),(108,p 0x32cb25a504d144d1883162882),(108,p 0x32caa4a504d13cb1483122082),(81,p 0x32ca64a504513cb14830e1882),(567,p 0x32ca64a5044f34910830e1882),(217,p 0x32ba64a5044f34910830e1882)] ?_
  decide +kernel

theorem step3581 : Forces 13 101 6 [2,0,1,0,0,0,0,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step3582 : Forces 13 101 6 [2,5,1,0,0,0,0,0,4,0,0,3] [] Required := by
  refine priced 9999 [(139,p 0x1964c524caa9a278c41862083102),(139,p 0x1964c524aaa9a278c41862082902),(416,p 0x1964c524aaa8a268a41852082902),(278,p 0x1964a5249a279a48841842082102),(1667,p 0x64a52889e6962108),(555,p 0x19294a2279a294a),(834,p 0xa52889e318c)] ?_
  decide +kernel

theorem step3583 : Forces 13 101 6 [2,0,1,5,0,0,0,0,4,0,0,3] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

theorem step3584 : Forces 13 101 6 [2,0,1,0,5,0,0,0,4,0,0,3] [] Required := by
  refine priced 9999 [(238,p 0x1964c524cae992628f1c831a3082),(286,p 0x1964c524caa992628d1883162882),(95,p 0x1964c524ba6990628d1883162882),(571,p 0x1964c5249a678e628b1483121882),(334,p 0xc94a5113cd18c50e1882),(95,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step3585 : Forces 13 101 6 [2,0,1,0,0,5,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(357,p 0x1964c524cae51cc4cf1c831a3082),(357,p 0x1964c524aa649cc3cd1883122082),(357,p 0x195ca5249a239cc34910830e1882),(715,p 0x195ca52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step3586 : Forces 13 101 6 [2,0,1,0,0,0,5,0,4,0,0,3] [] Required := by
  refine priced 10000 [(300,p 0x1964c524c9683934cf1c831a2882),(773,p 0x1964c52499283933cb1483122082),(215,p 0x1964c524992838f3cb1483122082),(85,p 0x1964c524992838f3c910830e1882),(258,p 0x19294a10840d14a50e1882),(343,p 0xb5ac294a)] ?_
  decide +kernel

theorem step3587 : Forces 13 101 6 [2,0,1,0,0,0,0,5,4,0,0,3] [] Required := by
  refine priced 10004 [(902,p 0x1964c524629055344d1883162882),(82,p 0x1964c52462904d344b1483122082),(82,p 0xcae52924d134910830e1882),(164,p 0x62d644f2c910830e1882),(163,p 0x62d63cd14a50e1882),(164,p 0x18b58f18c60e1882)] ?_
  decide +kernel

theorem step3588 : Forces 13 101 6 [2,0,1,0,0,0,0,0,4,5,0,3] [] Required := by
  refine priced 10003 [(179,p 0x19316a18b49955544f18831a3082),(178,p 0x19316a18b4955533cd1883162882),(536,p 0x19316a18b4954d13cb1483122082),(536,p 0x19316a18b4954cf3cb14830e1882),(178,p 0xc98b5133cf34910830e1882),(179,p 0x62d644f3cd10840e1882)] ?_
  decide +kernel

theorem step9365 : Forces 13 101 7 [2,0,1,0,0,0,0,0,4,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step9366 : Forces 13 101 7 [2,6,1,0,0,0,0,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9367 : Forces 13 101 7 [2,0,1,6,0,0,0,0,4,0,5,3] [] Required := by
  refine priced 10004 [(94,p 0x64c524ca699e394818a3162882),(437,p 0x64c524aa699e394818a3162882),(94,p 0x64c524aa699a314818a3162882),(688,p 0x64c524aa699a314814a3122082),(125,p 0x64b5249a679a294814a3122082),(62,p 0x4cf18c60a1082),(500,p 0x39ce)] ?_
  decide +kernel

theorem step9368 : Forces 13 101 7 [2,0,1,0,6,0,0,0,4,0,5,3] [] Required := by
  refine priced 10003 [(307,p 0x64c524cae992628f1c831a3082),(289,p 0x64c524caa990628d1883162882),(72,p 0x64c5249a688e628b1483121882),(433,p 0x64c5249a678e628b1483121882),(72,p 0x64c5249a678e628b14830e1882),(271,p 0x14a5113cd18c50e1882),(181,p 0x44f18c60e1882)] ?_
  decide +kernel

theorem step9369 : Forces 13 101 7 [2,0,1,0,0,6,0,0,4,0,5,3] [] Required := by
  refine priced 10000 [(238,p 0x64c524ca649cc44d1883122082),(952,p 0x64c524aa649cc3cd1883122082),(239,p 0x5ca52499e39cc34910830e1882),(476,p 0xa52889e39cc18a50e1882)] ?_
  decide +kernel

theorem step9370 : Forces 13 101 7 [2,0,1,0,0,0,6,0,4,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x64c52499283933cb1483122082)] ?_
  decide +kernel

theorem step9371 : Forces 13 101 7 [2,0,1,0,0,0,0,6,4,0,5,3] [] Required := by
  refine priced 10000 [(887,p 0x64c524629055344d1883162882),(161,p 0x64c52452904d334b1483122082),(81,p 0x4cf34910830e1882),(121,p 0x4cf18a50e1882),(81,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step9372 : Forces 13 101 7 [2,0,1,0,0,0,0,0,4,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step3589 : Forces 13 101 6 [2,0,1,0,0,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step9365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9366⟩, True.intro⟩, step9367⟩, step9368⟩, step9369⟩, step9370⟩, step9371⟩, True.intro⟩, step9372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1159 : Forces 13 101 5 [2,0,1,0,0,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step3581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3582⟩, True.intro⟩, step3583⟩, step3584⟩, step3585⟩, step3586⟩, step3587⟩, True.intro⟩, step3588⟩, step3589⟩, True.intro⟩
  decide +kernel

theorem step1160 : Forces 13 101 5 [2,0,1,0,0,0,0,0,0,4,0,3] [] Required := by
  refine priced 40 [(2,p 0x3262d465955344f1883162882),(1,p 0x3262d465955144d1883162882),(4,p 0x3262d455144f34910830e1882)] ?_
  decide +kernel

theorem step3590 : Forces 13 101 6 [2,0,1,0,0,0,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step3591 : Forces 13 101 6 [2,5,1,0,0,0,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step3592 : Forces 13 101 6 [2,0,1,5,0,0,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(333,p 0xcb2caa9a239481ca3162882),(223,p 0xcb2aa689e314818a3122082),(222,p 0xcb29a689a314818a3122082),(444,p 0xcb29a689a294814a3122082),(111,p 0xcaa9a289a294814a3122082),(223,p 0xca69a289a294814a3122082),(333,p 0x89e318c)] ?_
  decide +kernel

end Pure13L101
