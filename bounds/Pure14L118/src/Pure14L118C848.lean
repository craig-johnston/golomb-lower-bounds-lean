import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4758 : Forces 14 118 8 [1,0,0,7,0,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(208,p 0x1b356a36daa51cc44829069a3082),(209,p 0x1b356a36aaa49cc4472906962882),(208,p 0x1b356a36aa649cc3c72906922082),(625,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step4759 : Forces 14 118 8 [1,0,0,0,7,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x1b356a36daa51cc24e51e79a3082),(555,p 0x1b356a2a9a241cc1ce51a48e1882),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step11203 : Forces 14 118 9 [1,0,0,0,0,4,7,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94838941889e6962882),(2,p 0x1b356a2aa92838841879a4922082),(2,p 0x1ab5934c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39008 : Forces 14 118 11 [1,8,0,0,0,4,7,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step121735 : Forces 14 118 13 [1,8,10,0,0,4,7,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121736 : Forces 14 118 13 [1,8,10,12,0,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad46d529071483111ca40c51852882942),(334,p 0xd9ab51b54a41c520c4472903146),(333,p 0x6cd5a8aaa4a0e21061e3148),(333,p 0x6cd5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step121737 : Forces 14 118 13 [1,8,10,0,12,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290714830841478c41852082902),(513,p 0x6cd5a8aa6420e2106162106)] ?_
  decide +kernel

theorem step121738 : Forces 14 118 13 [1,8,10,0,0,4,7,12,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step121739 : Forces 14 118 13 [1,8,10,0,0,4,7,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121740 : Forces 14 118 13 [1,8,10,0,0,4,7,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step74315 : Forces 14 118 12 [1,8,10,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121736⟩, step121737⟩, True.intro⟩, True.intro⟩, step121738⟩, step121739⟩, True.intro⟩, step121740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39009 : Forces 14 118 11 [1,8,10,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step74315
  decide +kernel

theorem step39010 : Forces 14 118 11 [1,8,0,10,0,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0x6cd5a8daa520e29062241483c618830c2),(299,p 0x6cd5a8daa520e290622394834418820c2),(597,p 0x6cd5a8baa4a0e21061e394824418820c2),(298,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step39011 : Forces 14 118 11 [1,8,0,0,10,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 9998 [(67,p 0x6cd5a8db2520e29061482913c618830c2),(134,p 0x6cd5a8daa520e29061082913c618830c2),(537,p 0x6cd5a8daa520e290610828f34418820c2),(537,p 0x366ad4553210710830d24318818c2),(940,p 0x18c6)] ?_
  decide +kernel

theorem step39012 : Forces 14 118 11 [1,8,0,0,0,4,7,10,0,6,0,3,2] [] Required := by
  refine priced 9998 [(256,p 0x6cd5a8d94940a49c524c4cf2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c44f2c418820c2),(513,p 0x366ad454a4a04a4e3cd24418820c2),(256,p 0x1b356a2a4a503cb24318818c2)] ?_
  decide +kernel

theorem step39013 : Forces 14 118 11 [1,8,0,0,0,4,7,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step39014 : Forces 14 118 11 [1,8,0,0,0,4,7,0,0,6,10,3,2] [] Required := by
  refine priced 10000 [(550,p 0x1b54941c4a0c44f24418820c2),(826,p 0x1554941c420c3cd24418820c2),(92,p 0xaa6420e3cb24318818c2),(275,p 0x2a42103cb24318818c2),(92,p 0x2642103491c318818c2)] ?_
  decide +kernel

theorem step21011 : Forces 14 118 10 [1,8,0,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39009⟩, step39010⟩, step39011⟩, True.intro⟩, True.intro⟩, step39012⟩, step39013⟩, True.intro⟩, step39014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11204 : Forces 14 118 9 [1,8,0,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21011
  decide +kernel

theorem step11205 : Forces 14 118 9 [1,0,8,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(200,p 0xd9ab51b54a41c520c44f1c831a3082),(467,p 0xd9ab51b54a41c520c44f1883122082),(333,p 0xd9ab51554941c420c3cd1083122082),(333,p 0xd9ab5154c841c420c3cb10830e1882)] ?_
  decide +kernel

theorem step11206 : Forces 14 118 9 [1,0,0,8,0,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c4a0c4472906962882),(1,p 0xd9ab51554941c420c3c62904922082)] ?_
  decide +kernel

theorem step11207 : Forces 14 118 9 [1,0,0,0,8,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(475,p 0xd9ab51b5ca41c520c29052279a3082),(118,p 0xd9ab51b5ca41c4a0c21051e6962882),(60,p 0xd9ab51554941c420c21051a58e1882),(297,p 0x366ad455321071648e1882),(89,p 0x3662d455321071238e1882),(296,p 0x3662d455121071238e1882)] ?_
  decide +kernel

theorem step11208 : Forces 14 118 9 [1,0,0,0,0,4,7,8,0,6,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11209 : Forces 14 118 9 [1,0,0,0,0,4,7,0,8,6,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11210 : Forces 14 118 9 [1,0,0,0,0,4,7,0,0,6,8,3,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4760 : Forces 14 118 8 [1,0,0,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11204⟩, step11205⟩, step11206⟩, step11207⟩, True.intro⟩, True.intro⟩, step11208⟩, step11209⟩, True.intro⟩, step11210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11211 : Forces 14 118 9 [1,0,0,0,0,4,0,7,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939889e6962882),(2,p 0x1b356a2a52504c839879a4922082),(2,p 0x356b264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39015 : Forces 14 118 11 [1,8,0,0,0,4,0,7,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step74316 : Forces 14 118 12 [1,8,10,0,0,4,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step74317 : Forces 14 118 12 [1,8,10,11,0,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x366ad46cd4a0a94731320a40c51862883142),(119,p 0xd9ab51529282641cc3c62902946),(595,p 0x6cd5a8a94941320e61e3148),(119,p 0x6cd5a8a94941320e61a3148),(120,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step74318 : Forces 14 118 12 [1,8,10,0,11,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x366ad46cd4a0a94730939488e41862083102),(2,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730739468841842082102),(5,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step74319 : Forces 14 118 12 [1,8,10,0,0,4,11,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step74320 : Forces 14 118 12 [1,8,10,0,0,4,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step74321 : Forces 14 118 12 [1,8,10,0,0,4,0,7,0,6,11,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9a941324e62268c41842082102),(4,p 0xa92941120e61a68841842082102),(4,p 0x99294111ce61a2108),(4,p 0x264a501ce71a2108)] ?_
  decide +kernel

theorem step39016 : Forces 14 118 11 [1,8,10,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74317⟩, step74318⟩, True.intro⟩, step74319⟩, True.intro⟩, step74320⟩, True.intro⟩, step74321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39017 : Forces 14 118 11 [1,8,0,10,0,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step39018 : Forces 14 118 11 [1,8,0,0,10,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e612729134618830c2),(416,p 0x6cd5a8a94941320e60e728d24418820c2),(417,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step39019 : Forces 14 118 11 [1,8,0,0,0,4,10,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(204,p 0x6cd5a8d9a940a49c524c5513c618830c2),(204,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(204,p 0x366ad454a4a04a4e44d24418820c2),(612,p 0x366ad454a4a04a4e3cd24418820c2),(205,p 0x366ad454a4a04a4e3cd24318818c2)] ?_
  decide +kernel

theorem step39020 : Forces 14 118 11 [1,8,0,0,0,4,0,7,10,6,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step39021 : Forces 14 118 11 [1,8,0,0,0,4,0,7,0,6,10,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step21012 : Forces 14 118 10 [1,8,0,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step39015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39016⟩, step39017⟩, step39018⟩, True.intro⟩, step39019⟩, True.intro⟩, step39020⟩, True.intro⟩, step39021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11212 : Forces 14 118 9 [1,8,0,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21012
  decide +kernel

theorem step21013 : Forces 14 118 10 [1,0,8,0,0,4,0,7,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step74322 : Forces 14 118 12 [1,9,8,0,0,4,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step74323 : Forces 14 118 12 [1,9,8,11,0,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x366ad46cd4a0a94731320a40c51862883142),(119,p 0xd9ab51529282641cc3c62902946),(595,p 0x6cd5a8a94941320e61e3148),(119,p 0x6cd5a8a94941320e61a3148),(120,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step74324 : Forces 14 118 12 [1,9,8,0,11,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x366ad46cd4a0a94730939488e41862083102),(2,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730739468841842082102),(5,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step74325 : Forces 14 118 12 [1,9,8,0,0,4,11,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step74326 : Forces 14 118 12 [1,9,8,0,0,4,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74327 : Forces 14 118 12 [1,9,8,0,0,4,0,7,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step39022 : Forces 14 118 11 [1,9,8,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74323⟩, step74324⟩, True.intro⟩, step74325⟩, True.intro⟩, step74326⟩, True.intro⟩, step74327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21014 : Forces 14 118 10 [1,9,8,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39022
  decide +kernel

theorem step21015 : Forces 14 118 10 [1,0,8,9,0,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step21016 : Forces 14 118 10 [1,0,8,0,9,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step21017 : Forces 14 118 10 [1,0,8,0,0,4,9,7,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21018 : Forces 14 118 10 [1,0,8,0,0,4,0,7,9,6,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21019 : Forces 14 118 10 [1,0,8,0,0,4,0,7,0,6,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11213 : Forces 14 118 9 [1,0,8,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21014⟩, True.intro⟩, step21015⟩, step21016⟩, True.intro⟩, step21017⟩, True.intro⟩, step21018⟩, True.intro⟩, step21019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11214 : Forces 14 118 9 [1,0,0,8,0,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step11215 : Forces 14 118 9 [1,0,0,0,8,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11216 : Forces 14 118 9 [1,0,0,0,0,4,8,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11217 : Forces 14 118 9 [1,0,0,0,0,4,0,7,8,6,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11218 : Forces 14 118 9 [1,0,0,0,0,4,0,7,0,6,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step4761 : Forces 14 118 8 [1,0,0,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11212⟩, step11213⟩, step11214⟩, step11215⟩, True.intro⟩, step11216⟩, True.intro⟩, step11217⟩, True.intro⟩, step11218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4762 : Forces 14 118 8 [1,0,0,0,0,4,0,0,7,6,0,3,2] [] Required := by
  refine priced 10006 [(354,p 0x1b356a1ab49b54a39899e69a3082),(303,p 0x1b356a1ab49754939889e6962882),(101,p 0x1b356a1ab49554939879a5922082),(101,p 0x1b356a1ab4954c839879a5922082),(101,p 0x1b356a1ab4954c839879a4922082),(707,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4763 : Forces 14 118 8 [1,0,0,0,0,4,0,0,0,6,7,3,2] [] Required := by
  refine priced 10000 [(593,p 0x6d74c939889e5962882),(85,p 0x5d74c939879a5922082),(169,p 0x5d54c939879a4922082),(170,p 0x5d34c839879a4922082),(169,p 0x4d344739869648e1882),(424,p 0x4d344739869638e1882),(85,p 0x134c739c59238a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step2073 : Forces 14 118 7 [1,0,0,0,0,4,0,0,0,0,6,3,2] [] Required := by
  refine priced 10001 [(366,p 0x1b6d74c939889e6922082),(305,p 0x1b6d54c939889a6922082),(183,p 0x1b5d344839879a4922082),(183,p 0x1b55344839879a48e1882),(243,p 0x1b55344839869648e1882),(122,p 0x194d344839869648e1882),(976,p 0x1344739c59238a1082),(366,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step2074 : Forces 14 118 7 [1,0,0,0,0,0,4,0,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6d729072689e6962882),(2,p 0x6db55525072279a4922082),(2,p 0x6d54d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11219 : Forces 14 118 9 [1,6,0,0,0,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
