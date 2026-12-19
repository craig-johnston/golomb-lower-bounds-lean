import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4117 : Forces 15 137 11 [1,3,0,0,0,0,0,9,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c5245a9055344f34518828c2),(2,p 0x1d5cb52452904d13cd24418820c2),(2,p 0xbaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step4118 : Forces 15 137 11 [1,3,10,0,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9167 : Forces 15 137 12 [1,3,0,10,0,0,0,9,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step9168 : Forces 15 137 12 [1,3,11,10,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18091 : Forces 15 137 13 [1,3,0,10,11,0,0,9,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step18092 : Forces 15 137 13 [1,3,12,10,11,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18093 : Forces 15 137 13 [1,3,0,10,11,12,0,9,5,0,0,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9ca48c520a94730939441c834618830c2),(416,p 0x1d5ca52452904c839839ca24418820c2),(417,p 0xeae529229482639cc24418820c2),(417,p 0xa52839ce)] ?_
  decide +kernel

theorem step18094 : Forces 15 137 13 [1,3,0,10,11,0,12,9,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step18095 : Forces 15 137 13 [1,3,0,10,11,0,0,9,5,12,0,7,6,2] [] Required := by
  refine priced 9996 [(256,p 0x3a72d4396918b415549314418834618830c2),(513,p 0x3a72d4316916b4154c831439882c518828c2),(769,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step18096 : Forces 15 137 13 [1,3,0,10,11,0,0,9,5,0,12,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c631818c6)] ?_
  decide +kernel

theorem step9169 : Forces 15 137 12 [1,3,0,10,11,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18092⟩, True.intro⟩, True.intro⟩, step18093⟩, step18094⟩, True.intro⟩, True.intro⟩, step18095⟩, step18096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9170 : Forces 15 137 12 [1,3,0,10,0,11,0,9,5,0,0,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a41528e626414834618830c2),(833,p 0x757294914a41320e61a314824418820c2),(417,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step9171 : Forces 15 137 12 [1,3,0,10,0,0,11,9,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(455,p 0x75d354916a40a51c9a239482c518828c2),(227,p 0x7592d4914a40a51c99e314824418820c2),(113,p 0x1954a52479a294824318818c2),(1250,p 0x1954a52479a29481c318818c2),(114,p 0x1954a52479629481c318818c2)] ?_
  decide +kernel

theorem step9172 : Forces 15 137 12 [1,3,0,10,0,0,0,9,5,11,0,7,6,2] [] Required := by
  refine priced 10000 [(317,p 0x74e5a872d235682aaa6414834618830c2),(80,p 0x74e5a862d22d682a9a239482c518828c2),(635,p 0x1d316a2689a314824418820c2),(555,p 0x2d6b2269629481c318818c2),(794,p 0x79a294a)] ?_
  decide +kernel

theorem step9173 : Forces 15 137 12 [1,3,0,10,0,0,0,9,5,0,11,7,6,2] [] Required := by
  refine priced 10003 [(78,p 0x3a729235482e9a239482c518828c2),(155,p 0x3a729231482a99e31482c518828c2),(1317,p 0x2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step4119 : Forces 15 137 11 [1,3,0,10,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9168⟩, True.intro⟩, step9169⟩, step9170⟩, step9171⟩, True.intro⟩, True.intro⟩, step9172⟩, step9173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4120 : Forces 15 137 11 [1,3,0,0,10,0,0,9,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x65529492268c628b1c318818c2),(3334,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step9174 : Forces 15 137 12 [1,3,0,0,0,10,0,9,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step9175 : Forces 15 137 12 [1,3,11,0,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9176 : Forces 15 137 12 [1,3,0,11,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a41528e626414834618830c2),(833,p 0x757294914a41320e61a314824418820c2),(417,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step9177 : Forces 15 137 12 [1,3,0,0,11,10,0,9,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0x75d394918a41528e612729134618830c2),(416,p 0x7572d4914a41324e60e728d24418820c2),(834,p 0x655294910738b1c318818c2)] ?_
  decide +kernel

theorem step9178 : Forces 15 137 12 [1,3,0,0,0,10,11,9,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x1d5cb52452903cd24418820c2),(667,p 0x1954a524529034b1c318818c2),(667,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step9179 : Forces 15 137 12 [1,3,0,0,0,10,0,9,5,11,0,7,6,2] [] Required := by
  refine priced 9997 [(286,p 0x74e5a872d239682e51cc4d134618830c2),(285,p 0x74e5a872d235682a51cc4d134618830c2),(858,p 0xb5ac41ce2c91c318818c2),(571,p 0x739c59218c6)] ?_
  decide +kernel

theorem step9180 : Forces 15 137 12 [1,3,0,0,0,10,0,9,5,0,11,7,6,2] [] Required := by
  refine priced 99 [(2,p 0x3a729239482e51cc4cf34618830c2),(1,p 0x325a9229482641cc3cd24418820c2),(10,p 0x2e5a9229482641cc3cd24418820c2),(1,p 0x2e5a9229482639cc34d24418820c2),(1,p 0x1529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step4121 : Forces 15 137 11 [1,3,0,0,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9175⟩, step9176⟩, step9177⟩, True.intro⟩, step9178⟩, True.intro⟩, True.intro⟩, step9179⟩, step9180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4122 : Forces 15 137 11 [1,3,0,0,0,0,10,9,5,0,0,7,6,2] [] Required := by
  refine priced 33 [(1,p 0xeb25a92294814a3933cd24418820c2),(2,p 0x6d5294914a40f34b1c318818c2),(3,p 0x36a94a48f34b1c318818c2),(2,p 0x32a94a48f34b1c318818c2),(2,p 0x32a94a48d2cb1c318818c2),(3,p 0x1754a5246962108)] ?_
  decide +kernel

theorem step4123 : Forces 15 137 11 [1,3,0,0,0,0,0,9,5,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4124 : Forces 15 137 11 [1,3,0,0,0,0,0,9,5,0,10,7,6,2] [] Required := by
  refine priced 5001 [(111,p 0x74e5246a9055344d2c518828c2),(667,p 0x5cb52452904d13cd24418820c2)] ?_
  decide +kernel

theorem step2031 : Forces 15 137 10 [1,3,0,0,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step4117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4118⟩, step4119⟩, step4120⟩, step4121⟩, step4122⟩, True.intro⟩, True.intro⟩, step4123⟩, step4124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2032 : Forces 15 137 10 [1,3,0,0,0,0,0,0,5,9,0,7,6,2] [] Required := by
  refine priced 10004 [(619,p 0x1d396a1cb49755544f34518828c2),(103,p 0x1d396a1cb4975553cf2c518828c2),(103,p 0xc96b5133cf34b24418820c2),(309,p 0x16b5933cf2c91c318818c2),(1340,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step2033 : Forces 15 137 10 [1,3,0,0,0,0,0,0,5,0,9,7,6,2] [] Required := by
  refine priced 50 [(1,p 0xe9ca4995554cf34618830c2),(1,p 0xe98a49555344f2c518828c2),(1,p 0xe98a49555344d2c518828c2),(2,p 0xc94a4954d13cd24418820c2),(1,p 0xa94a49344f34b24318818c2),(1,p 0xa94a49344f34b1c318818c2),(1,p 0x294a2279a59218c6)] ?_
  decide +kernel

theorem step417 : Forces 15 137 7 [1,3,0,0,0,0,0,0,0,5,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0x3aeba72d465755344f34518828c2),(2,p 0x3aeba5ad45d54d13cd24418820c2),(2,p 0xeba5ad655344f3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

theorem step418 : Forces 15 137 7 [1,3,6,0,0,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(149,p 0x1d75d396a32baeaa678c41862083102),(123,p 0x1d75d396a32baa9a278c41862083102),(124,p 0x1d75d396a32baa9a278c41852082902),(248,p 0x1d75d316a2eaaa99e68a41852082902),(148,p 0x1d75d316a2eaa689e58a41842082102),(495,p 0x1d7592d6a2a9a279a48841842082102),(1238,p 0x1d64b5ac9a279a294a)] ?_
  decide +kernel

theorem step419 : Forces 15 137 7 [1,3,0,6,0,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(23,p 0x1d75d396a3acaaaa2394834618830c2),(94,p 0x1d75d396a32baaaa2394834618830c2),(234,p 0x1d75d396a32baaaa2394834518828c2),(246,p 0x1d75d396a32baa9a2394834518828c2),(141,p 0x1d75d396a32baa9a239482c518828c2),(93,p 0x1d75d396a32aaa9a239482c518828c2),(12,p 0x1d75b316a2eaa689a314824418820c2),(269,p 0x1d7592d6a2aaa279a294824418820c2),(211,p 0x1d318c2689e318c),(47,p 0x74c63089e318c),(211,p 0x1d318c1e318c)] ?_
  decide +kernel

theorem step420 : Forces 15 137 7 [1,3,0,0,6,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10004 [(870,p 0x1d75d396a32baa990628f34518828c2),(434,p 0x75d2d6b2a9a278c62891c318818c2),(653,p 0x735a)] ?_
  decide +kernel

theorem step810 : Forces 15 137 8 [1,3,0,0,0,6,0,0,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x1d75d396a32baa49cc44f34518828c2),(2,p 0x1d75d2d6a2eaa641cc3cd24418820c2),(2,p 0x75d2d6b2a9a239cc3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

theorem step811 : Forces 15 137 8 [1,3,7,0,0,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(85,p 0xebae9cb51d6572ce62278c41862083102),(29,p 0xebae9cb51d5d528e62278c41862083102),(426,p 0xebae9cb5195d528e62278c41862083102),(113,p 0xebae9cb5195d524e62268c41852082902),(29,p 0xebae9cb5195d524e61e68c41852082902),(255,p 0xebac96b51555120e61a48841842082102),(57,p 0xebac96b5154d11ce61a2108),(171,p 0xebac96b5154511ce61a2108),(255,p 0xebab96b5154511ce61a2108),(57,p 0x3ae96b5954511ce61a2108)] ?_
  decide +kernel

theorem step812 : Forces 15 137 8 [1,3,0,7,0,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(23,p 0xebae9cb51d65528e622394834618830c2),(94,p 0xebae9cb5195d528e622394834618830c2),(234,p 0xebae9cb5195d528e622394834518828c2),(246,p 0xebae9cb5195d524e622394834518828c2),(141,p 0xebae9cb5195d524e62239482c518828c2),(93,p 0xebae9cb51955524e62239482c518828c2),(12,p 0xebad98b51755320e61a314824418820c2),(269,p 0xebac96b5155511ce61a294824418820c2),(211,p 0x74c6309a239ce),(47,p 0x1d318c2239ce),(211,p 0x74c63039ce)] ?_
  decide +kernel

theorem step813 : Forces 15 137 8 [1,3,0,0,7,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 5000 [(52,p 0xebae9cb51d65728e614729134618830c2),(13,p 0xebae9cb51d5d528e612728f34618830c2),(285,p 0xebae9cb5195d524e612728f34618830c2),(130,p 0xebae98b5154d11ce60e728b1c318818c2),(136,p 0x1d74b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step814 : Forces 15 137 8 [1,3,0,0,0,6,7,0,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(72,p 0xebae9cb51d5cb41c520c4cf3c718838c2),(363,p 0xebae9cb5195ca41c520c44f34518828c2),(290,p 0xebae9cb5195ca41c4a0c44f2c518828c2),(145,p 0xebae9cb51754a41c4a0c44f2c518828c2),(72,p 0x75d5cb5a8aa2420e2c924318818c2),(362,p 0x1d74b5acaa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step815 : Forces 15 137 8 [1,3,0,0,0,6,0,7,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0xebae9cb5192d282a51cc44f34618830c2),(238,p 0xebae9cb5192d282a51cc44d2c518828c2),(238,p 0xebae98b51529282641cc3cd24418820c2),(238,p 0xebac96b51529282241cc3491c318818c2),(239,p 0x366318)] ?_
  decide +kernel

theorem step816 : Forces 15 137 8 [1,3,0,0,0,6,0,0,7,5,0,0,0,2] [] Required := by
  refine priced 10001 [(121,p 0xebae9cb50e5a4cae51cc4d13c618830c2),(169,p 0xebae9cb50e5a4bae51cc4cf3c618830c2),(121,p 0xebae9cb50e5a4baa51cc4cf34618830c2),(193,p 0xebae9cb50e5a4baa51cc3cf2c518828c2),(217,p 0xebae98b50b5a4aaa49cc3cd2c518828c2),(145,p 0x1d74b5aca9e39cc2c91c318818c2),(73,p 0x1d74b5ac99e39cc2c91c318818c2),(145,p 0x1d398c2639ce2c91c318818c2),(120,p 0xd6b439ce)] ?_
  decide +kernel

theorem step817 : Forces 15 137 8 [1,3,0,0,0,6,0,0,0,5,7,0,0,2] [] Required := by
  refine priced 100 [(1,p 0xeba7316398a3abaa51cc44f34618830c2),(5,p 0xeba7316398a32baa51cc44f34618830c2),(1,p 0xeba7316398a2eaaa49cc44d24418820c2),(1,p 0xeba7316398a2eaaa49cc3cd24418820c2),(1,p 0xeba7316398a2eaa649cc3cd24418820c2),(1,p 0x75d318b2a9a241cc34924318818c2),(2,p 0x1d398c2a9a239cc3491c318818c2),(1,p 0x366318)] ?_
  decide +kernel

theorem step818 : Forces 15 137 8 [1,3,0,0,0,6,0,0,0,5,0,7,0,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cd61d396a3acaa51cc44f34618830c2),(161,p 0xe9cd61d396a32baa51cc44f34618830c2),(288,p 0xe9cd61d396a32baa51cc44f34518828c2),(321,p 0xe9cd61d316a2aaa641cc3cd24418820c2),(64,p 0xe9cd6192d6a2a9a241cc3491c318818c2),(64,p 0x3a73582d6b2a9a239cc3491c318818c2),(192,p 0x3a73582d6b2a8a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1339 : Forces 15 137 9 [1,3,0,0,0,6,0,0,0,5,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x75d396a32baa49cc44f34518828c2),(2,p 0x75d2d6a2eaa641cc3cd24418820c2),(2,p 0x1d2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1340 : Forces 15 137 9 [1,3,8,0,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 10003 [(174,p 0x3ae9cb51d5d728e62278c41862083102),(261,p 0x3ae9cb5195d528e62278c41862083102),(261,p 0x3ae9cb5175d524e62268c41852082902),(347,p 0xeb25ad45534483986922106),(261,p 0xeae5ad45534473986922106),(261,p 0xeae5ad45513c73986922106)] ?_
  decide +kernel

theorem step1341 : Forces 15 137 9 [1,3,0,8,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 10003 [(556,p 0x3ae9cb51b5d528e622394834618830c2),(185,p 0x3ae98b51755524e61e314824418820c2),(185,p 0x3ae98b51555320e61e314824418820c2),(185,p 0x3ad98b51555320e61e314824418820c2),(185,p 0x318c2239ce)] ?_
  decide +kernel

theorem step1342 : Forces 15 137 9 [1,3,0,0,8,6,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 10003 [(97,p 0x3ae9cb51d65728e61472913c718838c2),(241,p 0x3ae9cb51d5d528e610728f34618830c2),(435,p 0x3ae9cb5195d524e610728f34518828c2),(193,p 0x3ab96b5154511ce60e72891c318818c2),(242,p 0x74b5acaa278e73091c318818c2)] ?_
  decide +kernel

theorem step1343 : Forces 15 137 9 [1,3,0,0,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x3ae9cb5195ca41c520c44f34518828c2),(417,p 0x1d5cb5a8aa2420e34924318818c2),(417,p 0x6318)] ?_
  decide +kernel

theorem step1344 : Forces 15 137 9 [1,3,0,0,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 9999 [(248,p 0x3ae9cb5192d282a51cc44f34618830c2),(497,p 0x3ae9cb5192d282a51cc44f34518828c2),(62,p 0x3ae9cb51729282641cc3cd24418820c2),(125,p 0x3ad98b51529282241cc34b24418820c2),(310,p 0x3ab96b51525282239cc3491c318818c2),(311,p 0x6318)] ?_
  decide +kernel

theorem step1345 : Forces 15 137 9 [1,3,0,0,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine priced 10000 [(130,p 0x3ae9cb50e5a4bae51cc4cf34618830c2),(649,p 0x3ae9cb50d5a4baa51cc44f34518828c2),(130,p 0x1d5cb5a8aa239cc34b24418820c2),(130,p 0x74b5ac9a239cc34b1c318818c2),(260,p 0x358c2239ce2c91c318818c2),(130,p 0x39ce)] ?_
  decide +kernel

theorem step1346 : Forces 15 137 9 [1,3,0,0,0,6,0,0,0,5,8,0,7,2] [] Required := by
  refine priced 10002 [(466,p 0x3a7316398a36baa51cc44f34618830c2),(52,p 0x3a7316398a32baa51cc44f34618830c2),(363,p 0x3a7316398a2eaaa49cc44d2c418820c2),(52,p 0x1d398b2aaa241cc34d24418820c2),(51,p 0x398c2a9a241cc34924318818c2),(104,p 0x398c2a9a239cc34924318818c2),(52,p 0x398c2a9a239cc3491c318818c2),(52,p 0x398c2a8a239cc3491c318818c2)] ?_
  decide +kernel

theorem step4125 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step4126 : Forces 15 137 11 [1,3,10,0,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51955528e62278c41862083102),(1011,p 0xc96b5154d11ce61a58841842082102),(562,p 0xc96b5154d11ce61a2108),(112,p 0xc96b5154cf1ce61a2108),(674,p 0xc96b51544f1ce61a2108),(562,p 0x16b59544f1ce61a2108),(112,p 0x5ad65511ce71a2108)] ?_
  decide +kernel

theorem step4127 : Forces 15 137 11 [1,3,0,10,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine priced 9998 [(357,p 0xe9cb51b5d528e622394834618830c2),(357,p 0xe9cb5195d528e622394834518828c2),(179,p 0xe98b51755320e61e314824418820c2),(178,p 0xc96b51555120e61a294824418820c2),(179,p 0x2239ce)] ?_
  decide +kernel

theorem step4128 : Forces 15 137 11 [1,3,0,0,10,6,0,0,0,5,0,8,7,2] [] Required := by
  refine priced 9999 [(119,p 0xe9cb51d65528e614729134618830c2),(714,p 0xe9cb5195d524e610728f34518828c2),(238,p 0xb5acaa288e73091c318818c2),(239,p 0xb5acaa278e73091c318818c2)] ?_
  decide +kernel

theorem step4129 : Forces 15 137 11 [1,3,0,0,0,6,10,0,0,5,0,8,7,2] [] Required := by
  refine priced 10003 [(208,p 0xe9cb5195ca41c520c44f34518828c2),(417,p 0xe9cb51954a41c520c44f34518828c2),(208,p 0xe9cb51954a41c520c44f2c518828c2),(105,p 0xe9cb51754941c420c3cd24418820c2),(104,p 0x5cb5a8aa2420e3491c318818c2),(312,p 0xb5acaa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step9181 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step9182 : Forces 15 137 12 [1,3,11,0,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9183 : Forces 15 137 12 [1,3,0,11,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine priced 9998 [(556,p 0x74e5a8c96941528e622394834518828c2),(277,p 0x74e5a8c96941524e622394834518828c2),(278,p 0x64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step9184 : Forces 15 137 12 [1,3,0,0,11,6,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step9185 : Forces 15 137 12 [1,3,0,0,0,6,11,10,0,5,0,8,7,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step9186 : Forces 15 137 12 [1,3,0,0,0,6,0,10,11,5,0,8,7,2] [] Required := by
  refine priced 10005 [(519,p 0x74e5a872d231682a51cc4d134618830c2),(148,p 0x3a62d42d692641cc34d24418820c2),(74,p 0x3a62d42d692641cc34b24418820c2),(148,p 0x1b2d6a2641cc34b24418820c2),(74,p 0x192d6a2241cc34b24418820c2),(370,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step9187 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step4130 : Forces 15 137 11 [1,3,0,0,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step9181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9182⟩, step9183⟩, step9184⟩, True.intro⟩, step9185⟩, True.intro⟩, step9186⟩, True.intro⟩, step9187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4131 : Forces 15 137 11 [1,3,0,0,0,6,0,0,10,5,0,8,7,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step4132 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,5,10,8,7,2] [] Required := by
  refine collision 9 11 11 13 15 ?_
  decide +kernel

theorem step2034 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step4125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4126⟩, step4127⟩, step4128⟩, True.intro⟩, step4129⟩, step4130⟩, step4131⟩, True.intro⟩, step4132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1347 : Forces 15 137 9 [1,3,0,0,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine advance 12 14 ?_ step2034
  decide +kernel

theorem step819 : Forces 15 137 8 [1,3,0,0,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step1339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1340⟩, step1341⟩, step1342⟩, True.intro⟩, step1343⟩, step1344⟩, step1345⟩, True.intro⟩, step1346⟩, step1347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421 : Forces 15 137 7 [1,3,0,0,0,6,0,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step811⟩, step812⟩, step813⟩, True.intro⟩, step814⟩, step815⟩, step816⟩, True.intro⟩, step817⟩, step818⟩, step819⟩, True.intro⟩
  decide +kernel

theorem step422 : Forces 15 137 7 [1,3,0,0,0,0,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(72,p 0x1d75d396a3ab9683954cf3c718838c2),(363,p 0x1d75d396a32b94839544f34518828c2),(290,p 0x1d75d396a32b94839344f2c518828c2),(145,p 0x1d75d396a2ea94839344f2c518828c2),(72,p 0x1d7572d6a2a890838f2c924318818c2),(362,p 0x75d2d6b2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step820 : Forces 15 137 8 [1,3,0,0,0,0,0,6,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x1d75d396a325a5055344f34518828c2),(2,p 0x1d75d2d6a2e52504d13cd24418820c2),(2,p 0x75d2d6b2a4a5044f3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

theorem step821 : Forces 15 137 8 [1,3,7,0,0,0,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 9999 [(114,p 0xebae9cb5192d282aaa268c41862083102),(170,p 0xebae9cb5172d282aaa268c41862083102),(114,p 0xebae9cb5172d282a9a268c41852082902),(397,p 0xebae9cb5172d282a8a268a41852082902),(57,p 0xebac96b51529282689e58841842082102),(398,p 0xebac96b51529282689a48841842082102),(568,p 0x3ac96b5894a479a294a),(57,p 0x74c63079a294a),(227,p 0x1d318c1a294a),(57,p 0x74c630318c)] ?_
  decide +kernel

theorem step822 : Forces 15 137 8 [1,3,0,7,0,0,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(23,p 0xebae9cb51d31282aaa2394834618830c2),(94,p 0xebae9cb5192d282aaa2394834618830c2),(234,p 0xebae9cb5192d282aaa2394834518828c2),(246,p 0xebae9cb5192d282a9a2394834518828c2),(141,p 0xebae9cb5192d282a9a239482c518828c2),(93,p 0xebae9cb51929282a9a239482c518828c2),(12,p 0xebad98b51729282689a314824418820c2),(269,p 0xebac96b51529282279a294824418820c2),(211,p 0x3a631825291e318c),(258,p 0x1d318c1e318c)] ?_
  decide +kernel

theorem step823 : Forces 15 137 8 [1,3,0,0,7,0,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xebae9cb51931282a992629134618830c2),(357,p 0xebae9cb5192d282a992628f34518828c2),(357,p 0xebae9cb5172d282a990628d2c518828c2),(357,p 0x3ae96b59325282268c62891c318818c2),(179,p 0x366318)] ?_
  decide +kernel

theorem step824 : Forces 15 137 8 [1,3,0,0,0,7,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0xebae9cb5192d282a51cc44f34618830c2),(238,p 0xebae9cb5192d282a51cc44d2c518828c2),(238,p 0xebae98b51529282641cc3cd24418820c2),(238,p 0xebac96b51529282241cc3491c318818c2),(239,p 0x366318)] ?_
  decide +kernel

theorem step825 : Forces 15 137 8 [1,3,0,0,0,0,7,6,0,5,0,0,0,2] [] Required := by
  refine priced 10002 [(72,p 0xebae9cb51d2d281693954cf3c718838c2),(363,p 0xebae9cb5192d2814939544f34518828c2),(290,p 0xebae9cb5192d2814939344f2c518828c2),(145,p 0xebae9cb517292814939344f2c518828c2),(72,p 0x1d7572d6a14948f2c924318818c2),(362,p 0x75d2d6b14948f2c91c318818c2)] ?_
  decide +kernel

theorem step826 : Forces 15 137 8 [1,3,0,0,0,0,0,6,7,5,0,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0xebae9cb50e5a462d05d54d13c618830c2),(169,p 0xebae9cb50e5a45ad05d54cf3c618830c2),(121,p 0xebae9cb50e5a45ad05554cf34618830c2),(193,p 0xebae9cb50e5a45ad05553cf2c518828c2),(217,p 0x75d74c5a85ad25533cd2c518828c2),(218,p 0xeba5ad63cf2c91c318818c2),(145,p 0x3a73183cd2c91c318818c2),(120,p 0xd6b439ce)] ?_
  decide +kernel

theorem step827 : Forces 15 137 8 [1,3,0,0,0,0,0,6,0,5,7,0,0,2] [] Required := by
  refine priced 10002 [(835,p 0xeba7316398a325a5055344f34518828c2),(108,p 0xeba7316398a2e5a505533cb24418820c2),(19,p 0xeba7316318a2e4a5044f34924418820c2),(28,p 0x1d398c2e4a5044f3491c318818c2),(145,p 0x1d398c2a4a5044f3491c318818c2),(28,p 0xe98c60a4a488e63091c318818c2),(24,p 0x39ad22398c1c318818c2),(28,p 0x39ad1e398c1c318818c2)] ?_
  decide +kernel

theorem step828 : Forces 15 137 8 [1,3,0,0,0,0,0,6,0,5,0,7,0,2] [] Required := by
  refine priced 9998 [(83,p 0xe9cd61d396a3262505554d134618830c2),(250,p 0xe9cd61d396a325a5055544f34518828c2),(250,p 0xe9cd61d396a325a5055344d34518828c2),(250,p 0xe9cd61d396a2e525055344d2c518828c2),(42,p 0xe9cd6192d6a2a525045134b24418820c2),(375,p 0xe9cd6192d6a2a525045134b24318818c2),(83,p 0xd6b4318c)] ?_
  decide +kernel

theorem step1348 : Forces 15 137 9 [1,3,0,0,0,0,0,6,0,5,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x75d396a325a5055344f34518828c2),(2,p 0x75d2d6a2e52504d13cd24418820c2),(2,p 0x1d2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1349 : Forces 15 137 9 [1,3,8,0,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10004 [(244,p 0x3ae9cb5172d282aaa278c41852082902),(732,p 0x3ae9cb5172d282a9a268a41852082902),(244,p 0x3a5ad654a4a089e6962106),(487,p 0xc630318c)] ?_
  decide +kernel

theorem step1350 : Forces 15 137 9 [1,3,0,8,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10001 [(172,p 0x3ae9cb51d31282aaa6414834618830c2),(173,p 0x3ae9cb5192d282a9a2394834518828c2),(345,p 0x3ae9cb5172d282a9a239482c518828c2),(172,p 0x3ae96b51529282689a314824418820c2),(345,p 0x3ad96b51529282689a314824418820c2),(172,p 0x6318)] ?_
  decide +kernel

theorem step1351 : Forces 15 137 9 [1,3,0,0,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10005 [(172,p 0x3ae9cb5192d282aa92629134618830c2),(771,p 0x3ae9cb5172d282a990628d2c518828c2),(35,p 0x3ad98b51529282a890628d2c518828c2),(103,p 0xe96b59529282278c628b1c318818c2),(17,p 0xe96b59529282268c628b1c318818c2),(103,p 0xe96b59525282268c62891c318818c2),(463,p 0xc630318c)] ?_
  decide +kernel

theorem step1352 : Forces 15 137 9 [1,3,0,0,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10003 [(163,p 0x3ae9cb5192d282a51cc44f34618830c2),(380,p 0x3ae9cb5192d282a51cc44f34518828c2),(327,p 0x3ae9cb5172d282a49cc44d2c518828c2),(108,p 0x3ac96b51529282241cc34b24418820c2),(218,p 0x3ab96b51525282239cc3491c318818c2),(543,p 0x6318)] ?_
  decide +kernel

theorem step1353 : Forces 15 137 9 [1,3,0,0,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine priced 9999 [(256,p 0x3ae9cb5172d2816939544f2c518828c2),(257,p 0x3ae9cb517292814939544f2c518828c2),(256,p 0x3ae9cb517292814939544d2c518828c2),(171,p 0x3ae9cb517292814939144d2c518828c2),(171,p 0x3ad98b51529281293913cb24418820c2),(171,p 0x74b5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step1354 : Forces 15 137 9 [1,3,0,0,0,0,0,6,8,5,0,0,7,2] [] Required := by
  refine priced 10000 [(130,p 0x3ae9cb50e5a45ad05d54cf34618830c2),(649,p 0x3ae9cb50d5a45ad055544f34518828c2),(130,p 0xeae5ad444f34b24418820c2),(130,p 0x3a5ad644f34b1c318818c2),(260,p 0x6b183cd2c91c318818c2),(130,p 0x39ce)] ?_
  decide +kernel

theorem step1355 : Forces 15 137 9 [1,3,0,0,0,0,0,6,0,5,8,0,7,2] [] Required := by
  refine priced 10004 [(244,p 0x3a7316398a2e5a5055544f34518828c2),(732,p 0x3a7316398a2e5a5055344d2c518828c2),(244,p 0x398c2a525044f34b24318818c2),(487,p 0xc630318c)] ?_
  decide +kernel

theorem step4133 : Forces 15 137 11 [1,3,0,0,0,0,0,6,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step4134 : Forces 15 137 11 [1,3,10,0,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 10000 [(930,p 0xe9cb51729282a9a268a41852082902),(233,p 0xc96b51529282289a58841842082102),(232,p 0xc96b51529282269a2108),(233,p 0x16b59525281e69a2108)] ?_
  decide +kernel

theorem step4135 : Forces 15 137 11 [1,3,0,10,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 10005 [(43,p 0xe9cb51931282aaa6414834618830c2),(44,p 0xe9cb51931282aaa2394834518828c2),(86,p 0xe9cb5192d282aaa2394834518828c2),(520,p 0xe9cb5192d282a9a2394834518828c2),(86,p 0xe9cb5192d282a9a239482c518828c2),(44,p 0xe9cb5172d282a9a239482c518828c2),(303,p 0xc96b51529282689a294824418820c2)] ?_
  decide +kernel

theorem step4136 : Forces 15 137 11 [1,3,0,0,10,0,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 82 [(1,p 0xe9cb5192d282aa90628f34618830c2),(1,p 0xe9cb5192d282aa90628f34518828c2),(4,p 0xe9cb5172d282a990628d2c518828c2),(2,p 0xe9cb51729282a990628d2c518828c2),(2,p 0x16b59529282278c628b1c318818c2)] ?_
  decide +kernel

theorem step9188 : Forces 15 137 12 [1,3,0,0,0,10,0,6,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step9189 : Forces 15 137 12 [1,3,11,0,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9190 : Forces 15 137 12 [1,3,0,11,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 9998 [(556,p 0x74e5a8c96941528e622394834518828c2),(277,p 0x74e5a8c96941524e622394834518828c2),(278,p 0x64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step18097 : Forces 15 137 13 [1,3,0,0,11,10,0,6,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18098 : Forces 15 137 13 [1,3,12,0,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18099 : Forces 15 137 13 [1,3,0,12,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step18100 : Forces 15 137 13 [1,3,0,0,11,10,12,6,0,5,0,8,7,2] [] Required := by
  refine priced 9999 [(952,p 0x1d396a2e5a50292712930f2c518828c2),(477,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step18101 : Forces 15 137 13 [1,3,0,0,11,10,0,6,12,5,0,8,7,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18102 : Forces 15 137 13 [1,3,0,0,11,10,0,6,0,5,12,8,7,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9191 : Forces 15 137 12 [1,3,0,0,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step18097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18098⟩, step18099⟩, True.intro⟩, True.intro⟩, step18100⟩, True.intro⟩, step18101⟩, True.intro⟩, step18102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9192 : Forces 15 137 12 [1,3,0,0,0,10,11,6,0,5,0,8,7,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step9193 : Forces 15 137 12 [1,3,0,0,0,10,0,6,11,5,0,8,7,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step9194 : Forces 15 137 12 [1,3,0,0,0,10,0,6,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step4137 : Forces 15 137 11 [1,3,0,0,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step9188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9189⟩, step9190⟩, step9191⟩, True.intro⟩, step9192⟩, True.intro⟩, step9193⟩, True.intro⟩, step9194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4138 : Forces 15 137 11 [1,3,0,0,0,0,10,6,0,5,0,8,7,2] [] Required := by
  refine priced 10000 [(333,p 0xe9cb5192d2814939544f2c518828c2),(667,p 0xe9cb517292814939344d2c518828c2),(333,p 0xb5aca92940f3491c318818c2),(334,p 0x63182108)] ?_
  decide +kernel

theorem step4139 : Forces 15 137 11 [1,3,0,0,0,0,0,6,10,5,0,8,7,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step4140 : Forces 15 137 11 [1,3,0,0,0,0,0,6,0,5,10,8,7,2] [] Required := by
  refine collision 9 11 11 13 15 ?_
  decide +kernel

theorem step2035 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step4133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4134⟩, step4135⟩, step4136⟩, step4137⟩, step4138⟩, True.intro⟩, step4139⟩, True.intro⟩, step4140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1356 : Forces 15 137 9 [1,3,0,0,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine advance 12 14 ?_ step2035
  decide +kernel

theorem step829 : Forces 15 137 8 [1,3,0,0,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step1348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1349⟩, step1350⟩, step1351⟩, step1352⟩, step1353⟩, True.intro⟩, step1354⟩, True.intro⟩, step1355⟩, step1356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423 : Forces 15 137 7 [1,3,0,0,0,0,0,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step821⟩, step822⟩, step823⟩, step824⟩, step825⟩, True.intro⟩, step826⟩, True.intro⟩, step827⟩, step828⟩, step829⟩, True.intro⟩
  decide +kernel

theorem step424 : Forces 15 137 7 [1,3,0,0,0,0,0,0,6,5,0,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x1d75d396a1cb4995d54d13c618830c2),(169,p 0x1d75d396a1cb4975d54cf3c618830c2),(121,p 0x1d75d396a1cb4975554cf34618830c2),(193,p 0x1d75d396a1cb4975553cf2c518828c2),(217,p 0x1d75d316a16b4955533cd2c518828c2),(145,p 0x3ae96b5953cf2c91c318818c2),(73,p 0x3ae96b5933cf2c91c318818c2),(145,p 0xe9cc6133cd2c91c318818c2),(120,p 0xd6b439ce)] ?_
  decide +kernel

theorem step425 : Forces 15 137 7 [1,3,0,0,0,0,0,0,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(835,p 0x1d74e62c731465755344f34518828c2),(108,p 0x1d74e62c73145d75533cb24418820c2),(19,p 0x1d74e62c63145d344f34924418820c2),(28,p 0x3a73185d344f3491c318818c2),(145,p 0x3a731855344f3491c318818c2),(28,p 0x74c630aa288e63091c318818c2),(24,p 0xe6b48a2398c1c318818c2),(28,p 0x39ad1e398c1c318818c2)] ?_
  decide +kernel

end Pure15L137
