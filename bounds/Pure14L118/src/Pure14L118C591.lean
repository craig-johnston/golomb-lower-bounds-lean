import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18180 : Forces 14 118 10 [1,7,0,0,3,0,0,0,9,5,0,4,2] [] Required := by
  refine priced 10003 [(250,p 0xd9ab50d5a4baa992628f34518828c2),(500,p 0xd9ab50d5a4baa990628f34518828c2),(167,p 0xd9ab50d5a4baa990628d2c518828c2),(125,p 0x6cc5a89a278e628b1c318818c2),(208,p 0x2d6b2279a318a1c318818c2)] ?_
  decide +kernel

theorem step18181 : Forces 14 118 10 [1,7,0,0,3,0,0,0,0,5,9,4,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step3744 : Forces 14 118 8 [1,0,7,0,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(455,p 0x1b356a36baa990628f1883162882),(454,p 0x1b356a36aaa890628d1883162882),(227,p 0x6cd5a8aaa89e398a14840e1882),(909,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step3745 : Forces 14 118 8 [1,0,0,7,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa99062873106962882),(1,p 0x1b356a2aaa688e62863104922082)] ?_
  decide +kernel

theorem step3746 : Forces 14 118 8 [1,0,0,0,3,7,0,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36baa49cc20e51e6962882),(370,p 0x1b356a2eaa241cc20e51a58e1882),(370,p 0x44739c38a1082)] ?_
  decide +kernel

theorem step3747 : Forces 14 118 8 [1,0,0,0,3,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(649,p 0x1b356a36b94839320c51e6962882),(130,p 0x1b356a36a94839120c51e6962882),(260,p 0x1b356a2aa92839120c51658e1882),(130,p 0x1b356a2a99083911cc51648e1882),(130,p 0x10840631838a1082),(259,p 0x38a1082)] ?_
  decide +kernel

theorem step8987 : Forces 14 118 9 [1,0,0,0,3,0,0,7,0,5,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34229 : Forces 14 118 11 [1,8,0,0,3,0,0,7,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step65374 : Forces 14 118 12 [1,8,10,0,3,0,0,7,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65375 : Forces 14 118 12 [1,8,10,11,3,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step65376 : Forces 14 118 12 [1,8,10,0,3,11,0,7,0,5,0,4,2] [] Required := by
  refine priced 10001 [(207,p 0x366ad46cd4a0a94730a39488e41862083102),(237,p 0x366ad46cd4a0a92730839478c41852082902),(148,p 0x366ad46cb4a0a90730839478c41852082902),(532,p 0xd9ab51529282241cc20e51a2906)] ?_
  decide +kernel

theorem step65377 : Forces 14 118 12 [1,8,10,0,3,0,11,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step65378 : Forces 14 118 12 [1,8,10,0,3,0,0,7,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step65379 : Forces 14 118 12 [1,8,10,0,3,0,0,7,0,5,11,4,2] [] Required := by
  refine priced 9998 [(571,p 0xd96941544831468c41852082902),(286,p 0xb94941344831468a41852082902),(857,p 0xa9294113c73142908)] ?_
  decide +kernel

theorem step34230 : Forces 14 118 11 [1,8,10,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65375⟩, True.intro⟩, step65376⟩, step65377⟩, True.intro⟩, step65378⟩, True.intro⟩, step65379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34231 : Forces 14 118 11 [1,8,0,10,3,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step34232 : Forces 14 118 11 [1,8,0,0,3,10,0,7,0,5,0,4,2] [] Required := by
  refine priced 9998 [(54,p 0x6cd5a8d9a941528e61472913c618830c2),(707,p 0x6cd5a8d96941524e610728f34518828c2),(217,p 0x6cd5a8a94941120e610728d2c318818c2),(163,p 0x6cd5a8a92941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step34233 : Forces 14 118 11 [1,8,0,0,3,0,10,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(638,p 0x6cd5a8d96940a49c990628f34518828c2),(107,p 0x6cd5a8d96940a49c890628f2c518828c2),(212,p 0x6cd5a8a94940949c890628d2c318818c2),(213,p 0x366ad454a4a0890628b2c318818c2)] ?_
  decide +kernel

theorem step34234 : Forces 14 118 11 [1,8,0,0,3,0,0,7,10,5,0,4,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step34235 : Forces 14 118 11 [1,8,0,0,3,0,0,7,0,5,10,4,2] [] Required := by
  refine priced 9998 [(496,p 0x1b31282a890629134518828c2),(142,p 0x17292826890628f2c518828c2),(71,p 0x15292822890628d2c318818c2),(1135,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step18182 : Forces 14 118 10 [1,8,0,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34230⟩, step34231⟩, True.intro⟩, step34232⟩, step34233⟩, True.intro⟩, step34234⟩, True.intro⟩, step34235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8988 : Forces 14 118 9 [1,8,0,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18182
  decide +kernel

theorem step8989 : Forces 14 118 9 [1,0,8,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab51b35282aa92629118831a3082),(150,p 0xd9ab51b2d282a990628f1883162882),(298,p 0xd9ab51b2d282a890628d1883162882),(149,p 0xd9ab517292826890628d1883162882),(448,p 0xd9ab515292826890628b14830e1882)] ?_
  decide +kernel

theorem step8990 : Forces 14 118 9 [1,0,0,8,3,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51529282688e62863104922082)] ?_
  decide +kernel

theorem step8991 : Forces 14 118 9 [1,0,0,0,3,8,0,7,0,5,0,4,2] [] Required := by
  refine priced 9998 [(617,p 0xd9ab51b35282a49cc24e52269a3082),(62,p 0xd9ab51529282241cc20e51a6962882),(370,p 0xd9ab51525282241cc20e51638e1882)] ?_
  decide +kernel

theorem step8992 : Forces 14 118 9 [1,0,0,0,3,0,8,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(513,p 0xd9ab51b2d2814939320c51e6962882),(256,p 0xd9ab517292814939120c51a5962882),(513,p 0xd9ab515292812939120c51658e1882)] ?_
  decide +kernel

theorem step8993 : Forces 14 118 9 [1,0,0,0,3,0,0,7,8,5,0,4,2] [] Required := by
  refine priced 10000 [(135,p 0xd9ab50d5a462d055324c51e69a2882),(541,p 0xd9ab50d5a45ad055320c51e6962882),(157,p 0x6cd5a85ad24d120c51a5962882),(135,p 0x366ad44d120c51658e1882),(91,p 0x3662d444f1cc51638e1882),(45,p 0x6ad644f18c51638e1882),(157,p 0x6ad644f18c51238e1882),(45,p 0x6ad644d18c51238e1882),(1307,p 0x1084)] ?_
  decide +kernel

theorem step8994 : Forces 14 118 9 [1,0,0,0,3,0,0,7,0,5,8,4,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055320c51e6962882),(2,p 0x2a52504d11cc51a4922082),(2,p 0x264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step3748 : Forces 14 118 8 [1,0,0,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step8987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8988⟩, step8989⟩, step8990⟩, True.intro⟩, step8991⟩, step8992⟩, True.intro⟩, step8993⟩, True.intro⟩, step8994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3749 : Forces 14 118 8 [1,0,0,0,3,0,0,0,7,5,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab49755320c51e6962882),(217,p 0x1ab59344f18c51238e1882)] ?_
  decide +kernel

theorem step3750 : Forces 14 118 8 [1,0,0,0,3,0,0,0,0,5,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d755320c51e6962882),(2,p 0x5554d11cc51a4922082),(2,p 0x4d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step816 : Forces 14 118 6 [1,0,0,0,3,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x1b6d74d320c51e5962882),(834,p 0x174d344f18c51638e1882)] ?_
  decide +kernel

theorem step358 : Forces 14 118 5 [1,0,0,0,0,3,0,0,0,0,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6db6d754939889e6962882),(2,p 0x1b6db5554c839879a4922082),(2,p 0x1b6d54d344739869238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1694 : Forces 14 118 7 [1,4,0,0,0,3,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6baa49cc44f34518828c2),(2,p 0xdb6daaaa641cc3cd24418820c2),(2,p 0xdb6aa69a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1695 : Forces 14 118 7 [1,4,6,0,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(278,p 0x6db6db5d528e62268c41862083102),(278,p 0x6db6db5d524e62268c41862083102),(555,p 0x6db5d54d120e61a48841842082102),(278,p 0x1b6d75534473986922106),(555,p 0x6d755344f1ce61a2108),(556,p 0x6d755344739c294a)] ?_
  decide +kernel

theorem step3751 : Forces 14 118 8 [1,4,0,6,0,3,0,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5d524e622394834518828c2),(2,p 0x6db6d555320e61e314824418820c2),(2,p 0x1b6d54d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3752 : Forces 14 118 8 [1,4,7,6,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0x36db6db6a9473131ca40c51862883142),(113,p 0x36db6daea9473131ca40c51862883142),(228,p 0x36db6daea9273111ca40c51862883142),(454,p 0x6db6d755324e61e3148),(227,p 0x6db6d54d120e61e3148),(228,p 0x1b6d54d3447398314a),(1136,p 0x6318)] ?_
  decide +kernel

theorem step3753 : Forces 14 118 8 [1,4,0,6,7,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(192,p 0x36db6daea92730839441c834618830c2),(577,p 0x36db6daea92730839439c834518828c2),(193,p 0x36db6baa992730839439c834518828c2),(192,p 0x1b6ca52889e39cc)] ?_
  decide +kernel

theorem step3754 : Forces 14 118 8 [1,4,0,6,0,3,7,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(233,p 0x36db6dae520e29062239483c618830c2),(232,p 0x36db6baa4a0e25061e394824418820c2),(620,p 0x36db6ba64a0e25061e394824418820c2),(78,p 0x36db6aa64a0e25061e394824418820c2),(155,p 0x36db6aa64a0e21061e314824418820c2),(77,p 0x36daeaa64a0e21061e314824418820c2),(465,p 0xd630aa64210)] ?_
  decide +kernel

theorem step3755 : Forces 14 118 8 [1,4,0,6,0,3,0,7,0,0,0,0,2] [] Required := by
  refine priced 10002 [(400,p 0x36db6d9a941528e626414834618830c2),(67,p 0x36db6b94941324e61e314824418820c2),(466,p 0x36db6a94941320e61e314824418820c2),(134,p 0x36db2a92941320e61a314824418820c2),(66,p 0x36daea92941320e61a314824418820c2),(134,p 0x36daea92941120e61a314824418820c2),(466,p 0x325ad6)] ?_
  decide +kernel

theorem step3756 : Forces 14 118 8 [1,4,0,6,0,3,0,0,7,0,0,0,2] [] Required := by
  refine priced 10002 [(191,p 0x36db66a925d524e626414834618830c2),(246,p 0x36db66a925d324e622394834618830c2),(765,p 0x36db65a9255324e61e314824418820c2),(28,p 0x36dae52924d320e61a314824418820c2),(163,p 0x325ad6)] ?_
  decide +kernel

theorem step3757 : Forces 14 118 8 [1,4,0,6,0,3,0,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x36d9ab51b5d528e622414834618830c2),(833,p 0x36d9ab51755320e61e314824418820c2)] ?_
  decide +kernel

theorem step8995 : Forces 14 118 9 [1,4,0,6,0,3,0,0,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e622394834518828c2),(2,p 0x366b166d555320e61e314824418820c2),(2,p 0xd9ac5954d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8996 : Forces 14 118 9 [1,4,8,6,0,3,0,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36daea9273111ca40c51852882942),(62,p 0x1b358b36baa99073111ca40a51852882942),(27,p 0x1b358b36baa990730f18a40a51852882942),(418,p 0x366b166d755320e61e3148),(27,p 0x366b166d74d31ce61e3148),(10,p 0x366b166534d11ce61a3148),(99,p 0x366b165d34d11ce61a2948),(275,p 0xd9ac5954d3447398314a),(89,p 0x366b165534c839c314a),(10,p 0x366b1655344839c294a),(179,p 0xd9ac59344739c294a)] ?_
  decide +kernel

theorem step8997 : Forces 14 118 9 [1,4,0,6,8,3,0,0,0,0,7,0,2] [] Required := by
  refine priced 10005 [(30,p 0x1b358b36daea94730939449c83c718838c2),(148,p 0x1b358b36daea92730839441c834618830c2),(623,p 0x1b358b36daea92730839439c834518828c2),(149,p 0x1b358b36baa992730839439c834518828c2),(59,p 0x1b358b2e9a2890730739418c6)] ?_
  decide +kernel

theorem step8998 : Forces 14 118 9 [1,4,0,6,0,3,8,0,0,0,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x1b358b36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step8999 : Forces 14 118 9 [1,4,0,6,0,3,0,8,0,0,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x1b358b36d98941524e622414834618830c2),(1,p 0x1b358b36b94941324e61e39482c418820c2),(2,p 0x1b358b36b94941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step9000 : Forces 14 118 9 [1,4,0,6,0,3,0,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(56,p 0x1b358b366a926d72ce62649483c718838c2),(57,p 0x1b358b366a926d528e626414834618830c2),(339,p 0x1b358b366a925d324e622394834618830c2),(678,p 0x1b358b365a9255324e61e314824418820c2),(56,p 0x1b358b2e52924d324e61e314824418820c2)] ?_
  decide +kernel

theorem step9001 : Forces 14 118 9 [1,4,0,6,0,3,0,0,0,8,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b5d524e622394834518828c2),(1,p 0x1b358b1ac51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step18183 : Forces 14 118 10 [1,4,0,6,0,3,0,0,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step18184 : Forces 14 118 10 [1,4,9,6,0,3,0,0,0,0,7,8,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step18185 : Forces 14 118 10 [1,4,0,6,9,3,0,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step18186 : Forces 14 118 10 [1,4,0,6,0,3,9,0,0,0,7,8,2] [] Required := by
  refine priced 50 [(1,p 0x36dae520e25062241483c618830c2),(1,p 0x36baa4a0e25061e39482c418820c2),(3,p 0x36baa4a0e25061e394824418820c2),(1,p 0x36aaa4a0e21061e314824418820c2),(1,p 0x36aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step65380 : Forces 14 118 12 [1,4,0,6,0,3,0,9,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65381 : Forces 14 118 12 [1,4,11,6,0,3,0,9,0,0,7,8,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step65382 : Forces 14 118 12 [1,4,0,6,11,3,0,9,0,0,7,8,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step65383 : Forces 14 118 12 [1,4,0,6,0,3,11,9,0,0,7,8,2] [] Required := by
  refine priced 7 [(1,p 0x1b5ca4a04a4e25261e39482c418820c2)] ?_
  decide +kernel

theorem step112278 : Forces 14 118 13 [1,4,0,6,0,3,0,9,11,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112279 : Forces 14 118 13 [1,4,12,6,0,3,0,9,11,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112280 : Forces 14 118 13 [1,4,0,6,12,3,0,9,11,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112281 : Forces 14 118 13 [1,4,0,6,0,3,12,9,11,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112282 : Forces 14 118 13 [1,4,0,6,0,3,0,9,11,12,7,8,2] [] Required := by
  refine priced 10003 [(227,p 0x1528e626394834618830c2),(228,p 0x1524e622394834618830c2),(454,p 0x1324e61e314824418820c2),(227,p 0x1120e61e314824418818c2),(228,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65384 : Forces 14 118 12 [1,4,0,6,0,3,0,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step112278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112279⟩, True.intro⟩, step112280⟩, True.intro⟩, step112281⟩, True.intro⟩, True.intro⟩, step112282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65385 : Forces 14 118 12 [1,4,0,6,0,3,0,9,0,11,7,8,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step34236 : Forces 14 118 11 [1,4,0,6,0,3,0,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step65380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65381⟩, True.intro⟩, step65382⟩, True.intro⟩, step65383⟩, True.intro⟩, step65384⟩, step65385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18187 : Forces 14 118 10 [1,4,0,6,0,3,0,9,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step34236
  decide +kernel

theorem step65386 : Forces 14 118 12 [1,4,0,6,0,3,0,0,9,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65387 : Forces 14 118 12 [1,4,11,6,0,3,0,0,9,0,7,8,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step65388 : Forces 14 118 12 [1,4,0,6,11,3,0,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step65389 : Forces 14 118 12 [1,4,0,6,0,3,11,0,9,0,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step112283 : Forces 14 118 13 [1,4,0,6,0,3,0,11,9,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112284 : Forces 14 118 13 [1,4,12,6,0,3,0,11,9,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112285 : Forces 14 118 13 [1,4,0,6,12,3,0,11,9,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112286 : Forces 14 118 13 [1,4,0,6,0,3,12,11,9,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112287 : Forces 14 118 13 [1,4,0,6,0,3,0,11,9,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65390 : Forces 14 118 12 [1,4,0,6,0,3,0,11,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step112283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112284⟩, True.intro⟩, step112285⟩, True.intro⟩, step112286⟩, True.intro⟩, True.intro⟩, step112287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65391 : Forces 14 118 12 [1,4,0,6,0,3,0,0,9,11,7,8,2] [] Required := by
  refine priced 10003 [(114,p 0x6d528e626394834618830c2),(113,p 0x5d528e626394834618830c2),(228,p 0x5d524e622394834618830c2),(454,p 0x55324e61e314824418820c2),(227,p 0x4d120e61e314824418818c2),(228,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step34237 : Forces 14 118 11 [1,4,0,6,0,3,0,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step65386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65387⟩, True.intro⟩, step65388⟩, True.intro⟩, step65389⟩, step65390⟩, True.intro⟩, step65391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18188 : Forces 14 118 10 [1,4,0,6,0,3,0,0,9,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step34237
  decide +kernel

theorem step18189 : Forces 14 118 10 [1,4,0,6,0,3,0,0,0,9,7,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1b5d528e622414834618830c2),(833,p 0x1755320e61e314824418820c2)] ?_
  decide +kernel

theorem step9002 : Forces 14 118 9 [1,4,0,6,0,3,0,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step18183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18184⟩, True.intro⟩, step18185⟩, True.intro⟩, step18186⟩, step18187⟩, step18188⟩, step18189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3758 : Forces 14 118 8 [1,4,0,6,0,3,0,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step8995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8996⟩, True.intro⟩, step8997⟩, True.intro⟩, step8998⟩, step8999⟩, step9000⟩, step9001⟩, True.intro⟩, step9002⟩, True.intro⟩
  decide +kernel

theorem step9003 : Forces 14 118 9 [1,4,0,6,0,3,0,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step9004 : Forces 14 118 9 [1,4,8,6,0,3,0,0,0,0,0,7,2] [] Required := by
  refine priced 10003 [(114,p 0xdb6db6a9473131ca40c51862883142),(113,p 0xdb6daea9473131ca40c51862883142),(228,p 0xdb6daea9273111ca40c51862883142),(454,p 0x1b6d755324e61e3148),(227,p 0x1b6d54d120e61e3148),(228,p 0x6d54d3447398314a)] ?_
  decide +kernel

theorem step9005 : Forces 14 118 9 [1,4,0,6,8,3,0,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(135,p 0xdb6daea92730839441c83c618830c2),(676,p 0xdb6daea92730839439c834518828c2),(135,p 0xdb6baa992730839439c834518828c2),(135,p 0x6d54d144739818c6)] ?_
  decide +kernel

theorem step9006 : Forces 14 118 9 [1,4,0,6,0,3,8,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(175,p 0xdb6dae520e25062241483c618830c2),(88,p 0xdb6daa4a0e25061e394834518828c2),(965,p 0xdb6baa4a0e25061e394824418820c2),(176,p 0xdaeaa6420e21061a314824418820c2)] ?_
  decide +kernel

theorem step34238 : Forces 14 118 11 [1,4,0,6,0,3,0,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34239 : Forces 14 118 11 [1,4,10,6,0,3,0,8,0,0,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34240 : Forces 14 118 11 [1,4,0,6,10,3,0,8,0,0,0,7,2] [] Required := by
  refine priced 23 [(1,p 0x6db6cb4a0a92730939441c83c618830c2),(1,p 0x6db6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step34241 : Forces 14 118 11 [1,4,0,6,0,3,10,8,0,0,0,7,2] [] Required := by
  refine priced 9999 [(58,p 0x6db6cb4a0524e29262649483c718838c2),(527,p 0x6db5ca4a04a4e252622394824418820c2),(117,p 0x6db54a4a04a4e252622394824418820c2),(760,p 0x36daa525025271e314824418820c2),(117,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step34242 : Forces 14 118 11 [1,4,0,6,0,3,0,8,10,0,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa41528e626414834618830c2),(416,p 0x6db2d4914a41324e61e314824418820c2),(417,p 0x36b94a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step34243 : Forces 14 118 11 [1,4,0,6,0,3,0,8,0,10,0,7,2] [] Required := by
  refine priced 10002 [(192,p 0x6cd5a8d9a941728e626414834618830c2),(257,p 0x6cd5a8d96941528e622394834618830c2),(64,p 0x6cd5a8b94941320e61e314824418820c2),(641,p 0x6cd5a8a94941320e61e314824418820c2),(64,p 0x6cd5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step65392 : Forces 14 118 12 [1,4,0,6,0,3,0,8,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65393 : Forces 14 118 12 [1,4,11,6,0,3,0,8,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step65394 : Forces 14 118 12 [1,4,0,6,11,3,0,8,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step65395 : Forces 14 118 12 [1,4,0,6,0,3,11,8,0,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step65396 : Forces 14 118 12 [1,4,0,6,0,3,0,8,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step65397 : Forces 14 118 12 [1,4,0,6,0,3,0,8,0,11,10,7,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(833,p 0xb94941320e61e394824418820c2),(278,p 0xb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step34244 : Forces 14 118 11 [1,4,0,6,0,3,0,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step65392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65393⟩, True.intro⟩, step65394⟩, True.intro⟩, step65395⟩, True.intro⟩, step65396⟩, step65397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18190 : Forces 14 118 10 [1,4,0,6,0,3,0,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34239⟩, True.intro⟩, step34240⟩, True.intro⟩, step34241⟩, True.intro⟩, step34242⟩, step34243⟩, step34244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9007 : Forces 14 118 9 [1,4,0,6,0,3,0,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18190
  decide +kernel

theorem step34245 : Forces 14 118 11 [1,4,0,6,0,3,0,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step34246 : Forces 14 118 11 [1,4,10,6,0,3,0,0,8,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step34247 : Forces 14 118 11 [1,4,0,6,10,3,0,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(105,p 0x6db35492ea94730939449c83c718838c2),(70,p 0x6db35492ea92730839439c83c718838c2),(667,p 0x6db35492ea92730839439c834518828c2),(70,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step34248 : Forces 14 118 11 [1,4,0,6,0,3,10,0,8,0,0,7,2] [] Required := by
  refine priced 10005 [(33,p 0x6db35492e520e29062641483c618830c2),(32,p 0x6db35492e520e290622394834618830c2),(196,p 0x6db35492a4a0e25061e394834618830c2),(1009,p 0x6db2d492a4a0e25061e394824418820c2),(131,p 0x6d72949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step65398 : Forces 14 118 12 [1,4,0,6,0,3,0,10,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65399 : Forces 14 118 12 [1,4,11,6,0,3,0,10,8,0,0,7,2] [] Required := by
  refine priced 10001 [(476,p 0xdb65a9229482641cc3462902946),(953,p 0x36b94a49320e61a3148),(952,p 0x36a94a4911ce61a3148)] ?_
  decide +kernel

theorem step65400 : Forces 14 118 12 [1,4,0,6,11,3,0,10,8,0,0,7,2] [] Required := by
  refine priced 10003 [(244,p 0x36d9aa48d520a94730939441c834618830c2),(244,p 0x36d9aa48b520a92730939441c834618830c2),(244,p 0x36d9aa48b520a92730939439c834618830c2),(1219,p 0xb94a50739c18c6)] ?_
  decide +kernel

theorem step65401 : Forces 14 118 12 [1,4,0,6,0,3,11,10,8,0,0,7,2] [] Required := by
  refine priced 99 [(3,p 0x36d9aa48d5205a8e29462649483c618830c2),(8,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step65402 : Forces 14 118 12 [1,4,0,6,0,3,0,10,8,11,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step65403 : Forces 14 118 12 [1,4,0,6,0,3,0,10,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step34249 : Forces 14 118 11 [1,4,0,6,0,3,0,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step65398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65399⟩, True.intro⟩, step65400⟩, True.intro⟩, step65401⟩, True.intro⟩, True.intro⟩, step65402⟩, step65403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34250 : Forces 14 118 11 [1,4,0,6,0,3,0,0,8,10,0,7,2] [] Required := by
  refine priced 10001 [(471,p 0x6cd5a86ad25d528e622394834618830c2),(262,p 0x6cd5a86ad255324e61e39482c418820c2),(366,p 0x6cd5a85ad255324e61e314824418820c2),(53,p 0x6cd5a85ad24d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step65404 : Forces 14 118 12 [1,4,0,6,0,3,0,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65405 : Forces 14 118 12 [1,4,11,6,0,3,0,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step65406 : Forces 14 118 12 [1,4,0,6,11,3,0,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step65407 : Forces 14 118 12 [1,4,0,6,0,3,11,0,8,0,10,7,2] [] Required := by
  refine priced 7 [(1,p 0x1b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step65408 : Forces 14 118 12 [1,4,0,6,0,3,0,11,8,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step65409 : Forces 14 118 12 [1,4,0,6,0,3,0,0,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step34251 : Forces 14 118 11 [1,4,0,6,0,3,0,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step65404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65405⟩, True.intro⟩, step65406⟩, True.intro⟩, step65407⟩, step65408⟩, True.intro⟩, step65409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18191 : Forces 14 118 10 [1,4,0,6,0,3,0,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step34245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34246⟩, True.intro⟩, step34247⟩, True.intro⟩, step34248⟩, step34249⟩, True.intro⟩, step34250⟩, step34251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9008 : Forces 14 118 9 [1,4,0,6,0,3,0,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18191
  decide +kernel

theorem step9009 : Forces 14 118 9 [1,4,0,6,0,3,0,0,0,8,0,7,2] [] Required := by
  refine priced 9998 [(93,p 0xd9ab51b6d528e622414834618830c2),(277,p 0xd9ab51b5d528e622414834618830c2),(186,p 0xd9ab51755324e61e394824418820c2),(370,p 0xd9ab51755320e61e314824418820c2),(370,p 0xd9ab51555120e61e314824418820c2)] ?_
  decide +kernel

theorem step34252 : Forces 14 118 11 [1,4,0,6,0,3,0,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step34253 : Forces 14 118 11 [1,4,10,6,0,3,0,0,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step34254 : Forces 14 118 11 [1,4,0,6,10,3,0,0,0,0,8,7,2] [] Required := by
  refine priced 10001 [(185,p 0x36daea92730839441c834618830c2),(556,p 0x36daea92730839439c834518828c2),(185,p 0x36caa992730839439c834518828c2),(370,p 0x154d13c739818c6)] ?_
  decide +kernel

theorem step34255 : Forces 14 118 11 [1,4,0,6,0,3,10,0,0,0,8,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36baa4a0e25061e39482c418820c2),(769,p 0x36ba64a0e21061e394824418820c2),(770,p 0x264210)] ?_
  decide +kernel

theorem step65410 : Forces 14 118 12 [1,4,0,6,0,3,0,10,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65411 : Forces 14 118 12 [1,4,11,6,0,3,0,10,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step65412 : Forces 14 118 12 [1,4,0,6,11,3,0,10,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step65413 : Forces 14 118 12 [1,4,0,6,0,3,11,10,0,0,8,7,2] [] Required := by
  refine priced 7 [(1,p 0x1b5ca4a04a4e25261e39482c418820c2)] ?_
  decide +kernel

theorem step112288 : Forces 14 118 13 [1,4,0,6,0,3,0,10,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112289 : Forces 14 118 13 [1,4,12,6,0,3,0,10,11,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112290 : Forces 14 118 13 [1,4,0,6,12,3,0,10,11,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112291 : Forces 14 118 13 [1,4,0,6,0,3,12,10,11,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112292 : Forces 14 118 13 [1,4,0,6,0,3,0,10,11,12,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65414 : Forces 14 118 12 [1,4,0,6,0,3,0,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step112288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112289⟩, True.intro⟩, step112290⟩, True.intro⟩, step112291⟩, True.intro⟩, True.intro⟩, step112292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65415 : Forces 14 118 12 [1,4,0,6,0,3,0,10,0,11,8,7,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step34256 : Forces 14 118 11 [1,4,0,6,0,3,0,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step65410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65411⟩, True.intro⟩, step65412⟩, True.intro⟩, step65413⟩, True.intro⟩, step65414⟩, step65415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65416 : Forces 14 118 12 [1,4,0,6,0,3,0,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65417 : Forces 14 118 12 [1,4,11,6,0,3,0,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step65418 : Forces 14 118 12 [1,4,0,6,11,3,0,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step65419 : Forces 14 118 12 [1,4,0,6,0,3,11,0,10,0,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step112293 : Forces 14 118 13 [1,4,0,6,0,3,0,11,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112294 : Forces 14 118 13 [1,4,12,6,0,3,0,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112295 : Forces 14 118 13 [1,4,0,6,12,3,0,11,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112296 : Forces 14 118 13 [1,4,0,6,0,3,12,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112297 : Forces 14 118 13 [1,4,0,6,0,3,0,11,10,12,8,7,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step65420 : Forces 14 118 12 [1,4,0,6,0,3,0,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step112293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112294⟩, True.intro⟩, step112295⟩, True.intro⟩, step112296⟩, True.intro⟩, True.intro⟩, step112297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65421 : Forces 14 118 12 [1,4,0,6,0,3,0,0,10,11,8,7,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step34257 : Forces 14 118 11 [1,4,0,6,0,3,0,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step65416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65417⟩, True.intro⟩, step65418⟩, True.intro⟩, step65419⟩, step65420⟩, True.intro⟩, step65421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34258 : Forces 14 118 11 [1,4,0,6,0,3,0,0,0,10,8,7,2] [] Required := by
  refine priced 9998 [(222,p 0x1b5d524e622394834518828c2),(445,p 0x1b55320e61e39482c418820c2),(222,p 0x1b55320e61e394824418820c2),(444,p 0x174d120e61e394824418820c2),(111,p 0x174d120e61a314824418820c2)] ?_
  decide +kernel

theorem step18192 : Forces 14 118 10 [1,4,0,6,0,3,0,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step34252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34253⟩, True.intro⟩, step34254⟩, True.intro⟩, step34255⟩, step34256⟩, step34257⟩, step34258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9010 : Forces 14 118 9 [1,4,0,6,0,3,0,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step18192
  decide +kernel

theorem step3759 : Forces 14 118 8 [1,4,0,6,0,3,0,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step9003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9004⟩, True.intro⟩, step9005⟩, True.intro⟩, step9006⟩, step9007⟩, step9008⟩, step9009⟩, step9010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1696 : Forces 14 118 7 [1,4,0,6,0,3,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3752⟩, True.intro⟩, step3753⟩, True.intro⟩, step3754⟩, step3755⟩, step3756⟩, step3757⟩, step3758⟩, step3759⟩, True.intro⟩
  decide +kernel

theorem step1697 : Forces 14 118 7 [1,4,0,0,6,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(225,p 0x6db6db6d528e612729134618830c2),(135,p 0x6db6db5d528e612728f34618830c2),(271,p 0x6db6db5d324e610728f34618830c2),(90,p 0x6db6554d120e60e728d1c318818c2),(45,p 0x6db5d54d120e60e728d1c318818c2),(585,p 0x6db5d54d11ce60e728b1c318818c2),(271,p 0x36b94a50842018c6)] ?_
  decide +kernel

end Pure14L118
