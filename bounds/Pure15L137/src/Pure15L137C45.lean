import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4101 : Forces 15 137 11 [1,3,0,0,0,9,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step4102 : Forces 15 137 11 [1,3,10,0,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9132 : Forces 15 137 12 [1,3,0,10,0,9,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step9133 : Forces 15 137 12 [1,3,11,10,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9134 : Forces 15 137 12 [1,3,0,10,11,9,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(192,p 0x75d394932a94730939449c83c618830c2),(193,p 0x75d394932a92730939441c834618830c2),(192,p 0x75d39492ea92730939441c834618830c2),(288,p 0x7592d492a992730739439c82c518828c2),(97,p 0x1754a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step18037 : Forces 15 137 13 [1,3,0,10,0,9,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18038 : Forces 15 137 13 [1,3,12,10,0,9,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18039 : Forces 15 137 13 [1,3,0,10,12,9,11,0,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca4972907148309414420834618830c2),(256,p 0xeb25a9254941c4a0c2c518828c2),(257,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step18040 : Forces 15 137 13 [1,3,0,10,0,9,11,12,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step35465 : Forces 15 137 15 [1,3,0,10,0,9,11,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35466 : Forces 15 137 15 [1,3,14,10,0,9,11,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step35467 : Forces 15 137 15 [1,3,0,10,14,9,11,0,5,12,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step40483 : Forces 15 137 17 [1,3,0,10,0,9,11,14,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40484 : Forces 15 137 17 [1,3,16,10,0,9,11,14,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step40485 : Forces 15 137 17 [1,3,0,10,16,9,11,14,5,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step40486 : Forces 15 137 17 [1,3,0,10,0,9,11,14,5,12,16,7,6,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step38550 : Forces 15 137 16 [1,3,0,10,0,9,11,14,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step40483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40484⟩, True.intro⟩, step40485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35468 : Forces 15 137 15 [1,3,0,10,0,9,11,14,5,12,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38550
  decide +kernel

theorem step35469 : Forces 15 137 15 [1,3,0,10,0,9,11,0,5,12,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28811 : Forces 15 137 14 [1,3,0,10,0,9,11,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step35465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35466⟩, True.intro⟩, step35467⟩, True.intro⟩, True.intro⟩, step35468⟩, True.intro⟩, True.intro⟩, step35469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18041 : Forces 15 137 13 [1,3,0,10,0,9,11,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28811
  decide +kernel

theorem step18042 : Forces 15 137 13 [1,3,0,10,0,9,11,0,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e5a0e290626394834618830c2),(76,p 0x1d39492a520e25061e394834618830c2),(909,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9135 : Forces 15 137 12 [1,3,0,10,0,9,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18038⟩, True.intro⟩, step18039⟩, True.intro⟩, True.intro⟩, step18040⟩, True.intro⟩, step18041⟩, step18042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18043 : Forces 15 137 13 [1,3,0,10,0,9,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18044 : Forces 15 137 13 [1,3,12,10,0,9,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18045 : Forces 15 137 13 [1,3,0,10,12,9,0,11,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(444,p 0x3ae9ca48c520a94730939441c834618830c2),(223,p 0x1d5cb52452904c839839ca24418820c2),(222,p 0xeae529229482639cc24418820c2),(667,p 0x65529492239cc1c318818c2)] ?_
  decide +kernel

theorem step18046 : Forces 15 137 13 [1,3,0,10,0,9,12,11,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step18047 : Forces 15 137 13 [1,3,0,10,0,9,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x3a72d439691ab41528e626414834618830c2),(2,p 0xe96b51320e61a314824418820c2),(1,p 0xe738529418c6),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step18048 : Forces 15 137 13 [1,3,0,10,0,9,0,11,5,0,12,7,6,2] [] Required := by
  refine priced 9996 [(208,p 0x1d39491ca41528e626414834618830c2),(209,p 0x192d4914a41320e61e314824418820c2),(833,p 0x172d4914a41320e61e314824418820c2),(208,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step9136 : Forces 15 137 12 [1,3,0,10,0,9,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18044⟩, True.intro⟩, step18045⟩, True.intro⟩, step18046⟩, True.intro⟩, True.intro⟩, step18047⟩, step18048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9137 : Forces 15 137 12 [1,3,0,10,0,9,0,0,5,11,0,7,6,2] [] Required := by
  refine priced 10004 [(244,p 0x74e5a872d25d528e626394834618830c2),(488,p 0x74e5a872d25d528e622394834518828c2),(488,p 0x16b5933c7398294a1c318818c2),(731,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step9138 : Forces 15 137 12 [1,3,0,10,0,9,0,0,5,0,11,7,6,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4103 : Forces 15 137 11 [1,3,0,10,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9133⟩, True.intro⟩, step9134⟩, True.intro⟩, step9135⟩, step9136⟩, True.intro⟩, step9137⟩, step9138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4104 : Forces 15 137 11 [1,3,0,0,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10006 [(556,p 0xeba72925d528e612729134618830c2),(277,p 0x75529492698e730b1c318818c2),(834,p 0x65529492678e730b1c318818c2)] ?_
  decide +kernel

theorem step9139 : Forces 15 137 12 [1,3,0,0,0,9,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step9140 : Forces 15 137 12 [1,3,11,0,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18049 : Forces 15 137 13 [1,3,0,11,0,9,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18050 : Forces 15 137 13 [1,3,12,11,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18051 : Forces 15 137 13 [1,3,0,11,12,9,10,0,5,0,0,7,6,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step18052 : Forces 15 137 13 [1,3,0,11,0,9,10,12,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step35470 : Forces 15 137 15 [1,3,0,11,0,9,10,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35471 : Forces 15 137 15 [1,3,14,11,0,9,10,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step35472 : Forces 15 137 15 [1,3,0,11,14,9,10,0,5,12,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step35473 : Forces 15 137 15 [1,3,0,11,0,9,10,14,5,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step35474 : Forces 15 137 15 [1,3,0,11,0,9,10,0,5,12,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28812 : Forces 15 137 14 [1,3,0,11,0,9,10,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step35470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35471⟩, True.intro⟩, step35472⟩, True.intro⟩, True.intro⟩, step35473⟩, True.intro⟩, True.intro⟩, step35474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18053 : Forces 15 137 13 [1,3,0,11,0,9,10,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28812
  decide +kernel

theorem step18054 : Forces 15 137 13 [1,3,0,11,0,9,10,0,5,0,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step9141 : Forces 15 137 12 [1,3,0,11,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18050⟩, True.intro⟩, step18051⟩, True.intro⟩, True.intro⟩, step18052⟩, True.intro⟩, step18053⟩, step18054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9142 : Forces 15 137 12 [1,3,0,0,11,9,10,0,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(208,p 0x75d39492e520e290612829134618830c2),(417,p 0x75d39492e520e250612828f34618830c2),(208,p 0x1b54a524992838b1c318818c2),(625,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step9143 : Forces 15 137 12 [1,3,0,0,0,9,10,11,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x1d5cb52452903cd24418820c2),(667,p 0x1954a524529034b1c318818c2),(667,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step9144 : Forces 15 137 12 [1,3,0,0,0,9,10,0,5,11,0,7,6,2] [] Required := by
  refine priced 9999 [(284,p 0x74e5a872d25ca41c520c4cf34618830c2),(425,p 0x74e5a872d25ca41c520c44f34518828c2),(568,p 0x2d6b26420e3491c318818c2),(212,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step9145 : Forces 15 137 12 [1,3,0,0,0,9,10,0,5,0,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x17294926420e34b1c318818c2)] ?_
  decide +kernel

theorem step4105 : Forces 15 137 11 [1,3,0,0,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9140⟩, step9141⟩, step9142⟩, True.intro⟩, True.intro⟩, step9143⟩, True.intro⟩, step9144⟩, step9145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4106 : Forces 15 137 11 [1,3,0,0,0,9,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step4107 : Forces 15 137 11 [1,3,0,0,0,9,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4108 : Forces 15 137 11 [1,3,0,0,0,9,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x5ca5249a639cc34b1c318818c2),(1666,p 0x5ca52499e39cc34b1c318818c2)] ?_
  decide +kernel

theorem step2029 : Forces 15 137 10 [1,3,0,0,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step4101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4102⟩, step4103⟩, step4104⟩, True.intro⟩, step4105⟩, step4106⟩, True.intro⟩, step4107⟩, step4108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4109 : Forces 15 137 11 [1,3,0,0,0,0,9,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step4110 : Forces 15 137 11 [1,3,10,0,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9146 : Forces 15 137 12 [1,3,0,10,0,0,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9147 : Forces 15 137 12 [1,3,11,10,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18055 : Forces 15 137 13 [1,3,0,10,11,0,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18056 : Forces 15 137 13 [1,3,12,10,11,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18057 : Forces 15 137 13 [1,3,0,10,11,12,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step18058 : Forces 15 137 13 [1,3,0,10,11,0,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step18059 : Forces 15 137 13 [1,3,0,10,11,0,9,0,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18060 : Forces 15 137 13 [1,3,0,10,11,0,9,0,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492e520e4c831439882c518828c2),(294,p 0x192d492a4a0e44731431882c418820c2),(883,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step9148 : Forces 15 137 12 [1,3,0,10,11,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18056⟩, True.intro⟩, True.intro⟩, step18057⟩, True.intro⟩, step18058⟩, True.intro⟩, step18059⟩, step18060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18061 : Forces 15 137 13 [1,3,0,10,0,11,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18062 : Forces 15 137 13 [1,3,12,10,0,11,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35475 : Forces 15 137 15 [1,3,0,10,12,11,9,0,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35476 : Forces 15 137 15 [1,3,14,10,12,11,9,0,5,0,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a),(2,p 0xeae5a9254941c420c),(2,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step35477 : Forces 15 137 15 [1,3,0,10,12,11,9,14,5,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40487 : Forces 15 137 17 [1,3,0,10,12,11,9,0,5,14,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40488 : Forces 15 137 17 [1,3,16,10,12,11,9,0,5,14,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40489 : Forces 15 137 17 [1,3,0,10,12,11,9,16,5,14,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step40490 : Forces 15 137 17 [1,3,0,10,12,11,9,0,5,14,16,7,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step38551 : Forces 15 137 16 [1,3,0,10,12,11,9,0,5,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step40487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40489⟩, True.intro⟩, True.intro⟩, step40490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35478 : Forces 15 137 15 [1,3,0,10,12,11,9,0,5,14,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38551
  decide +kernel

theorem step35479 : Forces 15 137 15 [1,3,0,10,12,11,9,0,5,0,14,7,6,2] [] Required := by
  refine priced 33 [(3,p 0x74c524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step28813 : Forces 15 137 14 [1,3,0,10,12,11,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35477⟩, True.intro⟩, step35478⟩, step35479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18063 : Forces 15 137 13 [1,3,0,10,12,11,9,0,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28813
  decide +kernel

theorem step18064 : Forces 15 137 13 [1,3,0,10,0,11,9,12,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step35480 : Forces 15 137 15 [1,3,0,10,0,11,9,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35481 : Forces 15 137 15 [1,3,14,10,0,11,9,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step40491 : Forces 15 137 17 [1,3,0,10,14,11,9,0,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40492 : Forces 15 137 17 [1,3,16,10,14,11,9,0,5,12,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step40493 : Forces 15 137 17 [1,3,0,10,14,11,9,16,5,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step40494 : Forces 15 137 17 [1,3,0,10,14,11,9,0,5,12,16,7,6,2] [] Required := by
  refine collision 3 6 9 12 35 ?_
  decide +kernel

theorem step38552 : Forces 15 137 16 [1,3,0,10,14,11,9,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step40491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40493⟩, True.intro⟩, True.intro⟩, step40494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35482 : Forces 15 137 15 [1,3,0,10,14,11,9,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38552
  decide +kernel

theorem step35483 : Forces 15 137 15 [1,3,0,10,0,11,9,14,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0x2d6b1629481c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step35484 : Forces 15 137 15 [1,3,0,10,0,11,9,0,5,12,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28814 : Forces 15 137 14 [1,3,0,10,0,11,9,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step35480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35481⟩, True.intro⟩, step35482⟩, True.intro⟩, True.intro⟩, step35483⟩, True.intro⟩, True.intro⟩, step35484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18065 : Forces 15 137 13 [1,3,0,10,0,11,9,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28814
  decide +kernel

theorem step18066 : Forces 15 137 13 [1,3,0,10,0,11,9,0,5,0,12,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x1d31492a520e25061e39482c418820c2),(1,p 0x192d492a4a0e21061e314824418820c2),(1,p 0x172d492a4a0e21061e314824418820c2),(1,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9149 : Forces 15 137 12 [1,3,0,10,0,11,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18062⟩, True.intro⟩, step18063⟩, True.intro⟩, True.intro⟩, step18064⟩, True.intro⟩, step18065⟩, step18066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9150 : Forces 15 137 12 [1,3,0,10,0,0,9,11,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(455,p 0x75d354916a40a51c9a239482c518828c2),(227,p 0x7592d4914a40a51c99e314824418820c2),(113,p 0x1954a52479a294824318818c2),(1250,p 0x1954a52479a29481c318818c2),(114,p 0x1954a52479629481c318818c2)] ?_
  decide +kernel

theorem step9151 : Forces 15 137 12 [1,3,0,10,0,0,9,0,5,11,0,7,6,2] [] Required := by
  refine priced 9997 [(156,p 0x74e5a872d25ca41caa239482c518828c2),(625,p 0x74e5a86ad254a41c99e39482c518828c2),(156,p 0x74c5a85ad254a41c99e314824418820c2),(2032,p 0x421034529418c6)] ?_
  decide +kernel

theorem step9152 : Forces 15 137 12 [1,3,0,10,0,0,9,0,5,0,11,7,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step4111 : Forces 15 137 11 [1,3,0,10,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9147⟩, True.intro⟩, step9148⟩, step9149⟩, True.intro⟩, step9150⟩, True.intro⟩, step9151⟩, step9152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9153 : Forces 15 137 12 [1,3,0,0,10,0,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9154 : Forces 15 137 12 [1,3,11,0,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18067 : Forces 15 137 13 [1,3,0,11,10,0,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18068 : Forces 15 137 13 [1,3,12,11,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18069 : Forces 15 137 13 [1,3,0,11,10,12,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step18070 : Forces 15 137 13 [1,3,0,11,10,0,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step18071 : Forces 15 137 13 [1,3,0,11,10,0,9,0,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18072 : Forces 15 137 13 [1,3,0,11,10,0,9,0,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492e520e4c831439882c518828c2),(294,p 0x192d492a4a0e44731431882c418820c2),(883,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step9155 : Forces 15 137 12 [1,3,0,11,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18068⟩, True.intro⟩, True.intro⟩, step18069⟩, True.intro⟩, step18070⟩, True.intro⟩, step18071⟩, step18072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18073 : Forces 15 137 13 [1,3,0,0,10,11,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step18074 : Forces 15 137 13 [1,3,12,0,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35485 : Forces 15 137 15 [1,3,0,12,10,11,9,0,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35486 : Forces 15 137 15 [1,3,14,12,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step35487 : Forces 15 137 15 [1,3,0,12,10,11,9,14,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae98a48a520528e2c518828c2),(834,p 0xcaa52921c318818c2)] ?_
  decide +kernel

theorem step35488 : Forces 15 137 15 [1,3,0,12,10,11,9,0,5,14,0,7,6,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step35489 : Forces 15 137 15 [1,3,0,12,10,11,9,0,5,0,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step28815 : Forces 15 137 14 [1,3,0,12,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35487⟩, True.intro⟩, step35488⟩, step35489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18075 : Forces 15 137 13 [1,3,0,12,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28815
  decide +kernel

theorem step18076 : Forces 15 137 13 [1,3,0,0,10,11,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18077 : Forces 15 137 13 [1,3,0,0,10,11,9,0,5,12,0,7,6,2] [] Required := by
  refine priced 10004 [(556,p 0x3a72d439692e520e290612828f3c618830c2),(185,p 0x3a72d439692e520e290612828f2c518828c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step18078 : Forces 15 137 13 [1,3,0,0,10,11,9,0,5,0,12,7,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1d39492e5a0e29061282913c618830c2),(351,p 0x1d39492e520e250612828f3c618830c2),(176,p 0xb96a493250710830d24418820c2),(702,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step9156 : Forces 15 137 12 [1,3,0,0,10,11,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18074⟩, step18075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18076⟩, True.intro⟩, step18077⟩, step18078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9157 : Forces 15 137 12 [1,3,0,0,10,0,9,11,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step9158 : Forces 15 137 12 [1,3,0,0,10,0,9,0,5,11,0,7,6,2] [] Required := by
  refine priced 9998 [(769,p 0x74e5a872d254a41c990628f2c518828c2),(769,p 0x5ad64c841c78c628b1c318818c2),(770,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step9159 : Forces 15 137 12 [1,3,0,0,10,0,9,0,5,0,11,7,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4112 : Forces 15 137 11 [1,3,0,0,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9154⟩, step9155⟩, True.intro⟩, step9156⟩, True.intro⟩, step9157⟩, True.intro⟩, step9158⟩, step9159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9160 : Forces 15 137 12 [1,3,0,0,0,10,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step9161 : Forces 15 137 12 [1,3,11,0,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18079 : Forces 15 137 13 [1,3,0,11,0,10,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18080 : Forces 15 137 13 [1,3,12,11,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35490 : Forces 15 137 15 [1,3,0,11,12,10,9,0,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35491 : Forces 15 137 15 [1,3,14,11,12,10,9,0,5,0,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a),(2,p 0xeae5a9254941c420c),(2,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step35492 : Forces 15 137 15 [1,3,0,11,12,10,9,14,5,0,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step35493 : Forces 15 137 15 [1,3,0,11,12,10,9,0,5,14,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step35494 : Forces 15 137 15 [1,3,0,11,12,10,9,0,5,0,14,7,6,2] [] Required := by
  refine priced 33 [(3,p 0x74c524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step28816 : Forces 15 137 14 [1,3,0,11,12,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35492⟩, True.intro⟩, step35493⟩, step35494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18081 : Forces 15 137 13 [1,3,0,11,12,10,9,0,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28816
  decide +kernel

theorem step18082 : Forces 15 137 13 [1,3,0,11,0,10,9,12,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step35495 : Forces 15 137 15 [1,3,0,11,0,10,9,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35496 : Forces 15 137 15 [1,3,14,11,0,10,9,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step35497 : Forces 15 137 15 [1,3,0,11,14,10,9,0,5,12,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step35498 : Forces 15 137 15 [1,3,0,11,0,10,9,14,5,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step35499 : Forces 15 137 15 [1,3,0,11,0,10,9,0,5,12,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28817 : Forces 15 137 14 [1,3,0,11,0,10,9,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step35495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35496⟩, True.intro⟩, step35497⟩, True.intro⟩, True.intro⟩, step35498⟩, True.intro⟩, True.intro⟩, step35499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18083 : Forces 15 137 13 [1,3,0,11,0,10,9,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28817
  decide +kernel

theorem step18084 : Forces 15 137 13 [1,3,0,11,0,10,9,0,5,0,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step9162 : Forces 15 137 12 [1,3,0,11,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18080⟩, True.intro⟩, step18081⟩, True.intro⟩, True.intro⟩, step18082⟩, True.intro⟩, step18083⟩, step18084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18085 : Forces 15 137 13 [1,3,0,0,11,10,9,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step18086 : Forces 15 137 13 [1,3,12,0,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35500 : Forces 15 137 15 [1,3,0,12,11,10,9,0,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35501 : Forces 15 137 15 [1,3,14,12,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step35502 : Forces 15 137 15 [1,3,0,12,11,10,9,14,5,0,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step35503 : Forces 15 137 15 [1,3,0,12,11,10,9,0,5,14,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step35504 : Forces 15 137 15 [1,3,0,12,11,10,9,0,5,0,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step28818 : Forces 15 137 14 [1,3,0,12,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35502⟩, True.intro⟩, step35503⟩, step35504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18087 : Forces 15 137 13 [1,3,0,12,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28818
  decide +kernel

theorem step18088 : Forces 15 137 13 [1,3,0,0,11,10,9,12,5,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18089 : Forces 15 137 13 [1,3,0,0,11,10,9,0,5,12,0,7,6,2] [] Required := by
  refine priced 10004 [(556,p 0x3a72d439692e520e290612828f3c618830c2),(185,p 0x3a72d439692e520e290612828f2c518828c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step18090 : Forces 15 137 13 [1,3,0,0,11,10,9,0,5,0,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step9163 : Forces 15 137 12 [1,3,0,0,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18086⟩, step18087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18088⟩, True.intro⟩, step18089⟩, step18090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9164 : Forces 15 137 12 [1,3,0,0,0,10,9,11,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x1d5cb52452903cd24418820c2),(667,p 0x1954a524529034b1c318818c2),(667,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step9165 : Forces 15 137 12 [1,3,0,0,0,10,9,0,5,11,0,7,6,2] [] Required := by
  refine priced 9999 [(284,p 0x74e5a872d25ca41c520c4cf34618830c2),(425,p 0x74e5a872d25ca41c520c44f34518828c2),(568,p 0x2d6b26420e3491c318818c2),(212,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step9166 : Forces 15 137 12 [1,3,0,0,0,10,9,0,5,0,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x17294926420e34b1c318818c2)] ?_
  decide +kernel

theorem step4113 : Forces 15 137 11 [1,3,0,0,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9161⟩, step9162⟩, step9163⟩, True.intro⟩, True.intro⟩, step9164⟩, True.intro⟩, step9165⟩, step9166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4114 : Forces 15 137 11 [1,3,0,0,0,0,9,10,5,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step4115 : Forces 15 137 11 [1,3,0,0,0,0,9,0,5,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4116 : Forces 15 137 11 [1,3,0,0,0,0,9,0,5,0,10,7,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74d524a92839344f2c518828c2),(476,p 0x64b52499283913cd24418820c2),(953,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2030 : Forces 15 137 10 [1,3,0,0,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step4109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4110⟩, step4111⟩, step4112⟩, step4113⟩, True.intro⟩, step4114⟩, True.intro⟩, step4115⟩, step4116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
