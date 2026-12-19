import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20137 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20138 : Forces 17 181 12 [1,3,11,0,0,6,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step39285 : Forces 17 181 13 [1,3,0,11,0,6,0,0,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step39286 : Forces 17 181 13 [1,3,12,11,0,6,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39287 : Forces 17 181 13 [1,3,0,11,12,6,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x4283588505a8db2b96730a39441c83c718838c2),(14006,p 0x42835884d5a8cb2b94730939439c834618830c2),(16807,p 0x42835884d5a8cb2a94730839439c834618830c2),(8403,p 0x42835884d5a8caea94730839439c834618830c2),(11205,p 0x4283587cd5a8caea94730839439c834618830c2),(2801,p 0x213dac3262d45d54c939839ca24418820c2),(1400,p 0x2139ac3262d45d54c839839ca24418820c2),(30813,p 0x2135ac3262d45d54c839839ca24418820c2),(4201,p 0xf9ad6192d6a2a9a241cc24318818c2),(4202,p 0x6b5a2d6b2a89e39cc1c318818c2),(9804,p 0x6b5a2d6b2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step39288 : Forces 17 181 13 [1,3,0,11,0,6,12,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(145,p 0x4283588505a8db2620e2d062641483c718838c2),(116,p 0x4283588505a8db25a0e2d062641483c718838c2),(174,p 0x42835874d5a8cae520e290622394834618830c2),(608,p 0x42735864c5a8baa4a0e21061e314824418820c2),(116,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step39289 : Forces 17 181 13 [1,3,0,11,0,6,0,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(526,p 0x42835884d5a8c98941528e622414834618830c2),(527,p 0x42735864c5a8b94941320e61e314824418820c2),(526,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step78286 : Forces 17 181 15 [1,3,0,11,0,6,0,0,12,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78287 : Forces 17 181 15 [1,3,14,11,0,6,0,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78288 : Forces 17 181 15 [1,3,0,11,14,6,0,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2141ac426ad4316932b94730939439c834618830c2),(521,p 0x2141ac426ad431692eb94730839439c834618830c2),(208,p 0x2141ac3662d431692ea94730839439c834618830c2),(104,p 0x39ce)] ?_
  decide +kernel

theorem step123112 : Forces 17 181 17 [1,3,0,11,0,6,14,0,12,9,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123113 : Forces 17 181 17 [1,3,16,11,0,6,14,0,12,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step123114 : Forces 17 181 17 [1,3,0,11,16,6,14,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123115 : Forces 17 181 17 [1,3,0,11,0,6,14,16,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(152,p 0x8506b109cb50c5a462d02d6726414834618830c2),(303,p 0x42835874d5a862d2316822394834618830c2),(757,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151890 : Forces 17 181 18 [1,3,0,11,0,6,14,0,12,9,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151891 : Forces 17 181 18 [1,3,17,11,0,6,14,0,12,9,16,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step151892 : Forces 17 181 18 [1,3,0,11,17,6,14,0,12,9,16,10,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step151893 : Forces 17 181 18 [1,3,0,11,0,6,14,17,12,9,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step151894 : Forces 17 181 18 [1,3,0,11,0,6,14,0,12,9,16,10,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step123116 : Forces 17 181 17 [1,3,0,11,0,6,14,0,12,9,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step151890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151891⟩, True.intro⟩, step151892⟩, True.intro⟩, True.intro⟩, step151893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123117 : Forces 17 181 17 [1,3,0,11,0,6,14,0,12,9,0,10,16,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x4282d43569325a0e2d062a41483c718838c2),(14006,p 0x426ad43169325a0e290626394834618830c2),(16807,p 0x426ad4316932520e290622394834618830c2),(8403,p 0x426ad431692e520e290622394834618830c2),(11205,p 0x3e6ad431692e520e290622394834618830c2),(2801,p 0x3262d42d692a4a0e25061e314824418820c2),(1400,p 0x3262d42d692a4a0e21061e314824418820c2),(30813,p 0x3262d42d692a4a0e21061e294824418820c2),(4201,p 0x64b5a89908388418314a24318818c2),(4202,p 0x16b588420314a1c318818c2),(9804,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97951 : Forces 17 181 16 [1,3,0,11,0,6,14,0,12,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123113⟩, True.intro⟩, step123114⟩, True.intro⟩, True.intro⟩, step123115⟩, True.intro⟩, True.intro⟩, step123116⟩, True.intro⟩, step123117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78289 : Forces 17 181 15 [1,3,0,11,0,6,14,0,12,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97951
  decide +kernel

theorem step78290 : Forces 17 181 15 [1,3,0,11,0,6,0,14,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a16b49320e61e314824418820c2),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78291 : Forces 17 181 15 [1,3,0,11,0,6,0,0,12,9,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78292 : Forces 17 181 15 [1,3,0,11,0,6,0,0,12,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61781 : Forces 17 181 14 [1,3,0,11,0,6,0,0,12,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78287⟩, True.intro⟩, step78288⟩, True.intro⟩, step78289⟩, step78290⟩, True.intro⟩, True.intro⟩, step78291⟩, True.intro⟩, step78292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39290 : Forces 17 181 13 [1,3,0,11,0,6,0,0,12,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61781
  decide +kernel

theorem step39291 : Forces 17 181 13 [1,3,0,11,0,6,0,0,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 10005 [(212,p 0x42835841ab20d51b6592ce62641483c718838c2),(353,p 0x42835841ab1ad51965728e622394834618830c2),(117,p 0x109ad61755120e61a314824418820c2),(165,p 0x109ad6174d120e61a314824418820c2),(118,p 0xe9ad6174d120e61a314824418820c2),(47,p 0x35ad2a89e39cc1c318818c2),(47,p 0x44739c18c6)] ?_
  decide +kernel

theorem step39292 : Forces 17 181 13 [1,3,0,11,0,6,0,0,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step20139 : Forces 17 181 12 [1,3,0,11,0,6,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39286⟩, True.intro⟩, step39287⟩, True.intro⟩, step39288⟩, step39289⟩, step39290⟩, True.intro⟩, step39291⟩, True.intro⟩, step39292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20140 : Forces 17 181 12 [1,3,0,0,11,6,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 99 [(1,p 0x8506b10a0b51965728e61472913c718838c2),(1,p 0x8506b109cb51965728e612729134618830c2),(1,p 0x8506b109cb51965728e612728f34618830c2),(1,p 0x8506b109ab51965728e612728f34618830c2),(2,p 0x8506b109ab5195d528e612728f34618830c2),(1,p 0x8506b0f9ab5195d528e612728f34618830c2),(1,p 0x1ad68b5acaa278e73091c318818c2),(2,p 0x6b5a2d6b2688e73891c318818c2),(1,p 0xd6b49a239ce1c318818c2)] ?_
  decide +kernel

theorem step39293 : Forces 17 181 13 [1,3,0,0,0,6,11,0,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step39294 : Forces 17 181 13 [1,3,12,0,0,6,11,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39295 : Forces 17 181 13 [1,3,0,12,0,6,11,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(145,p 0x4283588505a8db2620e2d062641483c718838c2),(116,p 0x4283588505a8db25a0e2d062641483c718838c2),(174,p 0x42835874d5a8cae520e290622394834618830c2),(608,p 0x42735864c5a8baa4a0e21061e314824418820c2),(116,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step39296 : Forces 17 181 13 [1,3,0,0,12,6,11,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9995 [(571,p 0x42835884f5a8db25a0e29061482913c718838c2),(286,p 0x1ad68b5ac99084091c318818c2),(572,p 0x6b5a4c842018c6)] ?_
  decide +kernel

theorem step78293 : Forces 17 181 15 [1,3,0,0,0,6,11,12,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step78294 : Forces 17 181 15 [1,3,14,0,0,6,11,12,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78295 : Forces 17 181 15 [1,3,0,14,0,6,11,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(357,p 0x2141ac4272d464c4a05a4e29262641483c618830c2),(714,p 0x109cd619316a2e525025271e314824418820c2),(119,p 0x109cd619316a2a525025271e314824418820c2),(120,p 0x16b5894a4294a1c318818c2),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step78296 : Forces 17 181 15 [1,3,0,0,14,6,11,12,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(351,p 0x2141ac426ad464b4a0524e292612928f34618830c2),(526,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step78297 : Forces 17 181 15 [1,3,0,0,0,6,11,12,14,9,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step78298 : Forces 17 181 15 [1,3,0,0,0,6,11,12,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step78299 : Forces 17 181 15 [1,3,0,0,0,6,11,12,0,9,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 12 16 29 ?_
  decide +kernel

theorem step61782 : Forces 17 181 14 [1,3,0,0,0,6,11,12,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78294⟩, step78295⟩, step78296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78297⟩, True.intro⟩, step78298⟩, True.intro⟩, step78299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39297 : Forces 17 181 13 [1,3,0,0,0,6,11,12,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61782
  decide +kernel

theorem step39298 : Forces 17 181 13 [1,3,0,0,0,6,11,0,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(143,p 0x4283588505a872d264c41c5a0c5513c718838c2),(144,p 0x4283588505a86ad264b41c5a0c5513c718838c2),(71,p 0x42835874d5a862d25ca41c520c44f34618830c2),(646,p 0x42735864c5a85ad254941c420c3cd24418820c2),(71,p 0x1ad68b5ac42103491c318818c2),(251,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step39299 : Forces 17 181 13 [1,3,0,0,0,6,11,0,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 9996 [(437,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(109,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(711,p 0x35ad2642102c91c318818c2),(109,p 0x4c84202108),(109,p 0x84202108)] ?_
  decide +kernel

theorem step39300 : Forces 17 181 13 [1,3,0,0,0,6,11,0,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step20141 : Forces 17 181 12 [1,3,0,0,0,6,11,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39294⟩, step39295⟩, step39296⟩, True.intro⟩, True.intro⟩, step39297⟩, step39298⟩, True.intro⟩, step39299⟩, True.intro⟩, step39300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39301 : Forces 17 181 13 [1,3,0,0,0,6,0,11,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step39302 : Forces 17 181 13 [1,3,12,0,0,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78300 : Forces 17 181 15 [1,3,0,12,0,6,0,11,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step78301 : Forces 17 181 15 [1,3,14,12,0,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x3e6b5864c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step78302 : Forces 17 181 15 [1,3,0,12,14,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 61 [(1,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(3,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(1,p 0x2141ac3662d464b4a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step78303 : Forces 17 181 15 [1,3,0,12,0,6,14,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(208,p 0x2141ac426ad464c4a0524e292622414834618830c2),(209,p 0x2141ac3a6ad464c4a0524e292622414834618830c2),(833,p 0x109cd619316a2e525025271e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step78304 : Forces 17 181 15 [1,3,0,12,0,6,0,11,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a16b49320e61e314824418820c2),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78305 : Forces 17 181 15 [1,3,0,12,0,6,0,11,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(417,p 0x74d6b0a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step78306 : Forces 17 181 15 [1,3,0,12,0,6,0,11,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step61783 : Forces 17 181 14 [1,3,0,12,0,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78301⟩, True.intro⟩, step78302⟩, True.intro⟩, step78303⟩, True.intro⟩, step78304⟩, True.intro⟩, step78305⟩, True.intro⟩, step78306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39303 : Forces 17 181 13 [1,3,0,12,0,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61783
  decide +kernel

theorem step39304 : Forces 17 181 13 [1,3,0,0,12,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(290,p 0x42835884e5a8c98941728e612729134618830c2),(290,p 0x42835884d5a8c98941528e612728f34618830c2),(145,p 0x4283587cd5a8c96941528e612728f34618830c2),(145,p 0x35ad16b5894a488e73091c318818c2),(144,p 0xd6b45ad625290e73891c318818c2),(145,p 0x1ad6894a439ce1c318818c2)] ?_
  decide +kernel

theorem step78307 : Forces 17 181 15 [1,3,0,0,0,6,12,11,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step78308 : Forces 17 181 15 [1,3,14,0,0,6,12,11,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78309 : Forces 17 181 15 [1,3,0,14,0,6,12,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(116,p 0x2141ac4282d464c4a05a4e2d262641483c718838c2),(233,p 0x2141ac4272d464c4a05a4e29262641483c618830c2),(814,p 0x109cd619316a2e525025271e314824418820c2),(116,p 0x16b5894a4294a1c318818c2),(233,p 0x5ad6)] ?_
  decide +kernel

theorem step78310 : Forces 17 181 15 [1,3,0,0,14,6,12,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(351,p 0x2141ac426ad464b4a0524e292612928f34618830c2),(526,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step78311 : Forces 17 181 15 [1,3,0,0,0,6,12,11,14,9,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step78312 : Forces 17 181 15 [1,3,0,0,0,6,12,11,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step78313 : Forces 17 181 15 [1,3,0,0,0,6,12,11,0,9,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 12 16 29 ?_
  decide +kernel

theorem step61784 : Forces 17 181 14 [1,3,0,0,0,6,12,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78308⟩, step78309⟩, step78310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78311⟩, True.intro⟩, step78312⟩, True.intro⟩, step78313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39305 : Forces 17 181 13 [1,3,0,0,0,6,12,11,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61784
  decide +kernel

theorem step78314 : Forces 17 181 15 [1,3,0,0,0,6,0,11,12,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step78315 : Forces 17 181 15 [1,3,14,0,0,6,0,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316918b41528e62278c41862083102),(1333,p 0x35ad16b58f1ce6162108)] ?_
  decide +kernel

theorem step78316 : Forces 17 181 15 [1,3,0,14,0,6,0,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(214,p 0x2141ac426ad4316918b41728e626394834618830c2),(374,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(214,p 0x213dac3262d4316916b41524e61e314824418820c2),(268,p 0x109cd619316a16b49320e61a314824418820c2),(53,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step78317 : Forces 17 181 15 [1,3,0,0,14,6,0,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 147 [(8,p 0x2141ac426ad4316918b41728e612728f34618830c2),(2,p 0x2141ac3a6ad4316916b41528e612728f34618830c2),(2,p 0x10a0d619316a16b49320e60e728d24418820c2),(1,p 0x1ad68b5ac88e73091c318818c2),(4,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step78318 : Forces 17 181 15 [1,3,0,0,0,6,14,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78319 : Forces 17 181 15 [1,3,0,0,0,6,0,11,12,9,14,10,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step78320 : Forces 17 181 15 [1,3,0,0,0,6,0,11,12,9,0,10,14,8,5,2] [] Required := by
  refine collision 7 10 11 14 32 ?_
  decide +kernel

theorem step61785 : Forces 17 181 14 [1,3,0,0,0,6,0,11,12,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78315⟩, step78316⟩, step78317⟩, True.intro⟩, step78318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78319⟩, True.intro⟩, step78320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39306 : Forces 17 181 13 [1,3,0,0,0,6,0,11,12,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61785
  decide +kernel

theorem step39307 : Forces 17 181 13 [1,3,0,0,0,6,0,11,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 10001 [(635,p 0x42835841ab1cd51931282e51cc45134618830c2),(79,p 0x109ad61729282241cc34924418820c2),(159,p 0x1cd69525282239cc34924318818c2),(79,p 0x1ad69525282239cc34924318818c2),(159,p 0x1ad69525282239cc3491c318818c2),(40,p 0x6b5a25292239cc2c91c318818c2),(119,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step39308 : Forces 17 181 13 [1,3,0,0,0,6,0,11,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step20142 : Forces 17 181 12 [1,3,0,0,0,6,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39302⟩, step39303⟩, step39304⟩, True.intro⟩, step39305⟩, True.intro⟩, step39306⟩, True.intro⟩, step39307⟩, True.intro⟩, step39308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39309 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39310 : Forces 17 181 13 [1,3,12,0,0,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78321 : Forces 17 181 15 [1,3,0,12,0,6,0,0,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78322 : Forces 17 181 15 [1,3,14,12,0,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78323 : Forces 17 181 15 [1,3,0,12,14,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78324 : Forces 17 181 15 [1,3,0,12,0,6,14,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step78325 : Forces 17 181 15 [1,3,0,12,0,6,0,14,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a16b49320e61e314824418820c2),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78326 : Forces 17 181 15 [1,3,0,12,0,6,0,0,11,9,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78327 : Forces 17 181 15 [1,3,0,12,0,6,0,0,11,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61786 : Forces 17 181 14 [1,3,0,12,0,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78322⟩, True.intro⟩, step78323⟩, True.intro⟩, step78324⟩, step78325⟩, True.intro⟩, True.intro⟩, step78326⟩, True.intro⟩, step78327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39311 : Forces 17 181 13 [1,3,0,12,0,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61786
  decide +kernel

theorem step39312 : Forces 17 181 13 [1,3,0,0,12,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step78328 : Forces 17 181 15 [1,3,0,0,0,6,12,0,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78329 : Forces 17 181 15 [1,3,14,0,0,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step123118 : Forces 17 181 17 [1,3,0,14,0,6,12,0,11,9,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123119 : Forces 17 181 17 [1,3,16,14,0,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step123120 : Forces 17 181 17 [1,3,0,14,16,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123121 : Forces 17 181 17 [1,3,0,14,0,6,12,16,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(196,p 0x10a0d621416a1cb48c5a062ce31662a49483c718838c2),(196,p 0x4283586cc5a862d22d682239482c518828c2),(784,p 0x2139ac3262d42d691e314824418820c2),(197,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step123122 : Forces 17 181 17 [1,3,0,14,0,6,12,0,11,9,16,10,0,8,5,2] [] Required := by
  refine priced 10000 [(452,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(113,p 0x42835835ab2a520e25061e314824418820c2),(847,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step123123 : Forces 17 181 17 [1,3,0,14,0,6,12,0,11,9,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97952 : Forces 17 181 16 [1,3,0,14,0,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123119⟩, True.intro⟩, step123120⟩, True.intro⟩, True.intro⟩, step123121⟩, True.intro⟩, True.intro⟩, step123122⟩, True.intro⟩, step123123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78330 : Forces 17 181 15 [1,3,0,14,0,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97952
  decide +kernel

theorem step78331 : Forces 17 181 15 [1,3,0,0,14,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78332 : Forces 17 181 15 [1,3,0,0,0,6,12,14,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78333 : Forces 17 181 15 [1,3,0,0,0,6,12,0,11,9,14,10,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78334 : Forces 17 181 15 [1,3,0,0,0,6,12,0,11,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61787 : Forces 17 181 14 [1,3,0,0,0,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78329⟩, step78330⟩, step78331⟩, True.intro⟩, True.intro⟩, step78332⟩, True.intro⟩, True.intro⟩, step78333⟩, True.intro⟩, step78334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39313 : Forces 17 181 13 [1,3,0,0,0,6,12,0,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61787
  decide +kernel

theorem step78335 : Forces 17 181 15 [1,3,0,0,0,6,0,12,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step78336 : Forces 17 181 15 [1,3,14,0,0,6,0,12,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316918b41528e62278c41862083102),(1333,p 0x35ad16b58f1ce6162108)] ?_
  decide +kernel

theorem step78337 : Forces 17 181 15 [1,3,0,14,0,6,0,12,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(214,p 0x2141ac426ad4316918b41728e626394834618830c2),(374,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(214,p 0x213dac3262d4316916b41524e61e314824418820c2),(268,p 0x109cd619316a16b49320e61a314824418820c2),(53,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step78338 : Forces 17 181 15 [1,3,0,0,14,6,0,12,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78339 : Forces 17 181 15 [1,3,0,0,0,6,14,12,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step78340 : Forces 17 181 15 [1,3,0,0,0,6,0,12,11,9,14,10,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step78341 : Forces 17 181 15 [1,3,0,0,0,6,0,12,11,9,0,10,14,8,5,2] [] Required := by
  refine collision 7 10 11 14 32 ?_
  decide +kernel

theorem step61788 : Forces 17 181 14 [1,3,0,0,0,6,0,12,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78336⟩, step78337⟩, step78338⟩, True.intro⟩, step78339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78340⟩, True.intro⟩, step78341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39314 : Forces 17 181 13 [1,3,0,0,0,6,0,12,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61788
  decide +kernel

theorem step39315 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,9,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39316 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20143 : Forces 17 181 12 [1,3,0,0,0,6,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39310⟩, step39311⟩, step39312⟩, True.intro⟩, step39313⟩, step39314⟩, True.intro⟩, True.intro⟩, step39315⟩, True.intro⟩, step39316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20144 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 10001 [(177,p 0x8506b0835641aa36cb259cc4d13c718838c2),(44,p 0x8506b0835641aa36cb259cc45134618830c2),(353,p 0x8506b0835639aa32cae51cc45134618830c2),(44,p 0x8506b0835639aa32cae51cc44f34618830c2),(88,p 0x1d35ac2e9a239cc34924418820c2),(89,p 0x35ad2689e39cc2c91c318818c2),(331,p 0xd6b49a239ce2c91c318818c2),(88,p 0x9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20145 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8341 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20138⟩, step20139⟩, step20140⟩, True.intro⟩, step20141⟩, step20142⟩, step20143⟩, True.intro⟩, step20144⟩, True.intro⟩, step20145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8342 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10006 [(69,p 0x861416a3edae59cc4cf34618830c2),(393,p 0x861356a32bae51cc44f34618830c2),(10,p 0x85d356a32baa49cc44f34518828c2),(29,p 0x85b316a2eaaa49cc44d24418820c2),(540,p 0x7592d6a2eaa241cc3cd24418820c2),(157,p 0x7592d6a2aaa241cc3cb1c318818c2),(158,p 0x6592d6a2a8a239cc3491c318818c2)] ?_
  decide +kernel

theorem step8343 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2cae51cc4cf34618830c2),(4,p 0x2185062cdb2bae51cc44f34618830c2),(12,p 0x2184e62cdb2baa49cc44f34518828c2),(8,p 0x216cc62ccaeaa641cc3cb24418820c2),(4,p 0x1b64c62cbaa8a239cc3491c318818c2),(2,p 0x1b318c2a9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8344 : Forces 17 181 11 [1,3,10,0,0,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

theorem step20146 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d965728e626394834618830c2),(4,p 0x10c283166d95d728e622394834618830c2),(12,p 0x10c273166d95d524e622394834518828c2),(8,p 0x10b6631665755320e61e294824418820c2),(4,p 0x36c98c597551447398314a1c318818c2),(2,p 0x36631855344739c294a1c318818c2)] ?_
  decide +kernel

theorem step20147 : Forces 17 181 12 [1,3,11,10,0,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step20148 : Forces 17 181 12 [1,3,0,10,11,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x861418b42db2b96730a39441c83c718838c2),(14006,p 0x861418b36cb2b94730939439c834618830c2),(16807,p 0x861418b36cb2a94730839439c834618830c2),(8403,p 0x861418b36caea94730839439c834618830c2),(11205,p 0x8613d8b36caea94730839439c834618830c2),(2801,p 0x42f98c5995d54c939839ca24418820c2),(1400,p 0x42e98c5995d54c839839ca24418820c2),(30813,p 0x42d98c5995d54c839839ca24418820c2),(4201,p 0x1f6cc62cbaa9a241cc24318818c2),(4202,p 0x6cc630aaa89e39cc1c318818c2),(9804,p 0x6cc630aa689e39cc1c318818c2)] ?_
  decide +kernel

theorem step20149 : Forces 17 181 12 [1,3,0,10,0,6,11,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b36cae5a0e290622394834618830c2),(555,p 0x85b318b32ba64a0e21061e314824418820c2),(556,p 0xc630aa64210)] ?_
  decide +kernel

theorem step20150 : Forces 17 181 12 [1,3,0,10,0,6,0,11,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(104,p 0x861418b3ac9894172ce622414834618830c2),(313,p 0x861418b36c98941728e622414834618830c2),(208,p 0x861418b36c96941728e622394834618830c2),(208,p 0x85b318b32b94941320e61a314824418820c2),(105,p 0x85b318b2ea92941320e61a294824418820c2),(104,p 0x759318b2ea92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step39317 : Forces 17 181 13 [1,3,0,10,0,6,0,0,11,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step39318 : Forces 17 181 13 [1,3,12,10,0,6,0,0,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39319 : Forces 17 181 13 [1,3,0,10,12,6,0,0,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x430a0c5a1354932b96730a39441c83c718838c2),(14006,p 0x430a0c59b314932b94730939439c834618830c2),(16807,p 0x430a0c59b314932a94730839439c834618830c2),(8403,p 0x430a0c59b31492ea94730839439c834618830c2),(11205,p 0x4309ec59b31492ea94730839439c834618830c2),(2801,p 0x217cc62cc96a4954c939839ca24418820c2),(1400,p 0x2174c62cc96a4954c839839ca24418820c2),(30813,p 0x216cc62cc96a4954c839839ca24418820c2),(4201,p 0xfb663165ca5249a241cc24318818c2),(4202,p 0x36631854a52489e39cc1c318818c2),(9804,p 0xd98c60a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step78342 : Forces 17 181 15 [1,3,0,10,0,6,12,0,11,0,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78343 : Forces 17 181 15 [1,3,14,10,0,6,12,0,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78344 : Forces 17 181 15 [1,3,0,10,14,6,12,0,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(131,p 0x10c283166cc524c96838a4184a0a34618830c2),(523,p 0x10c283166cc524b96838a418420a34618830c2),(261,p 0x85b318b325a9254941c420c24418820c2),(131,p 0x36c98c597294922420e1c318818c2),(65,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step78345 : Forces 17 181 15 [1,3,0,10,0,6,12,14,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2185062cd98a48b5205a8e294622394834618830c2),(555,p 0x85b318b325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step78346 : Forces 17 181 15 [1,3,0,10,0,6,12,0,11,14,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(303,p 0x2185062c83143989325a0e2d062641483c718838c2),(758,p 0x10b66316318a2a4a0e21061e314824418820c2),(151,p 0x10b66316318a26420e21061e314824418820c2),(606,p 0x6318)] ?_
  decide +kernel

theorem step123124 : Forces 17 181 17 [1,3,0,10,0,6,12,0,11,0,9,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123125 : Forces 17 181 17 [1,3,16,10,0,6,12,0,11,0,9,14,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a495250712830f1ca40c51852882942),(3,p 0xa5284210)] ?_
  decide +kernel

theorem step123126 : Forces 17 181 17 [1,3,0,10,16,6,12,0,11,0,9,14,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step123127 : Forces 17 181 17 [1,3,0,10,0,6,12,16,11,0,9,14,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(967,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step151895 : Forces 17 181 18 [1,3,0,10,0,6,12,0,11,16,9,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151896 : Forces 17 181 18 [1,3,17,10,0,6,12,0,11,16,9,14,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step151897 : Forces 17 181 18 [1,3,0,10,17,6,12,0,11,16,9,14,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step176782 : Forces 17 181 20 [1,3,0,10,0,6,12,17,11,16,9,14,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step176783 : Forces 17 181 20 [1,3,19,10,0,6,12,17,11,16,9,14,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 23 ?_
  decide +kernel

theorem step176784 : Forces 17 181 20 [1,3,0,10,19,6,12,17,11,16,9,14,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step176785 : Forces 17 181 20 [1,3,0,10,0,6,12,17,11,16,9,14,19,8,5,2] [] Required := by
  refine collision 8 10 12 14 27 ?_
  decide +kernel

theorem step170889 : Forces 17 181 19 [1,3,0,10,0,6,12,17,11,16,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step176782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176783⟩, True.intro⟩, step176784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151898 : Forces 17 181 18 [1,3,0,10,0,6,12,17,11,16,9,14,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step170889
  decide +kernel

theorem step151899 : Forces 17 181 18 [1,3,0,10,0,6,12,0,11,16,9,14,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step123128 : Forces 17 181 17 [1,3,0,10,0,6,12,0,11,16,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step151895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151896⟩, True.intro⟩, step151897⟩, True.intro⟩, True.intro⟩, step151898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123129 : Forces 17 181 17 [1,3,0,10,0,6,12,0,11,0,9,14,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97953 : Forces 17 181 16 [1,3,0,10,0,6,12,0,11,0,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step123124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123125⟩, True.intro⟩, step123126⟩, True.intro⟩, True.intro⟩, step123127⟩, True.intro⟩, step123128⟩, True.intro⟩, True.intro⟩, step123129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78347 : Forces 17 181 15 [1,3,0,10,0,6,12,0,11,0,9,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97953
  decide +kernel

theorem step78348 : Forces 17 181 15 [1,3,0,10,0,6,12,0,11,0,9,0,14,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0c59d35492e5a0e2d062641483c618830c2),(322,p 0x109ac5992d492a4a0e21061e314824418820c2),(161,p 0xf9ac5992d49264a0e21061e314824418820c2),(484,p 0xd98c5972d49264a0e21061e314824418820c2),(484,p 0x5294)] ?_
  decide +kernel

theorem step61789 : Forces 17 181 14 [1,3,0,10,0,6,12,0,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step78342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78343⟩, True.intro⟩, step78344⟩, True.intro⟩, True.intro⟩, step78345⟩, True.intro⟩, step78346⟩, True.intro⟩, step78347⟩, step78348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39320 : Forces 17 181 13 [1,3,0,10,0,6,12,0,11,0,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61789
  decide +kernel

theorem step39321 : Forces 17 181 13 [1,3,0,10,0,6,0,12,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 9998 [(123,p 0x430a0c59b314918a41728e626394834618830c2),(433,p 0x430a0c59b314918a41728e622394834618830c2),(61,p 0x430a0c59b314916a41728e622394834618830c2),(185,p 0x42d98c5992d4914a41324e61e314824418820c2),(186,p 0x216cc62cb96a49320e61a314824418820c2),(61,p 0x1d64c62cb94a49120e61a294824418820c2)] ?_
  decide +kernel

theorem step39322 : Forces 17 181 13 [1,3,0,10,0,6,0,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(95,p 0x430a0c59062873126572ce62641483c718838c2),(381,p 0x430a0c58d628631265728e622394834618830c2),(191,p 0x216cc62c631455320e61e314824418820c2),(476,p 0x216cc62c631455120e61e314824418820c2),(190,p 0xc63039ce)] ?_
  decide +kernel

theorem step39323 : Forces 17 181 13 [1,3,0,10,0,6,0,0,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42835841ab36629265528e622394834618830c2),(769,p 0x529444739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step39324 : Forces 17 181 13 [1,3,0,10,0,6,0,0,11,0,9,0,12,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1b318b325a9255320e61e294824418820c2)] ?_
  decide +kernel

theorem step20151 : Forces 17 181 12 [1,3,0,10,0,6,0,0,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step39317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39318⟩, True.intro⟩, step39319⟩, True.intro⟩, step39320⟩, step39321⟩, True.intro⟩, step39322⟩, True.intro⟩, step39323⟩, step39324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20152 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(159,p 0x861418b20c51b6592ce62641483c718838c2),(158,p 0x861418b1cc51b6572ce62641483c718838c2),(80,p 0x861418b1cc51965728e622394834618830c2),(79,p 0x861418b1ac5195d728e622394834618830c2),(556,p 0x85b318b18c51755120e61a314824418820c2)] ?_
  decide +kernel

theorem step20153 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(256,p 0x8506b083566d965728e622394834618830c2),(513,p 0x8506b083566d95d528e622394834618830c2),(257,p 0xaa689e39cc1c318818c2),(769,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step20154 : Forces 17 181 12 [1,3,0,10,0,6,0,0,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x4283166d95d728e622394834618830c2),(333,p 0x36631665755320e61e294824418820c2)] ?_
  decide +kernel

theorem step8345 : Forces 17 181 11 [1,3,0,10,0,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20147⟩, True.intro⟩, step20148⟩, True.intro⟩, step20149⟩, step20150⟩, step20151⟩, step20152⟩, True.intro⟩, step20153⟩, step20154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
