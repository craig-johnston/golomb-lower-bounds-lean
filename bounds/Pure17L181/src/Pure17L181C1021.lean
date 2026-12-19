import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53099 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53100 : Forces 17 181 13 [1,3,12,0,0,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5911ce7162108)] ?_
  decide +kernel

theorem step53101 : Forces 17 181 13 [1,3,0,12,0,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(141,p 0x86184e5a86ad265728e626394834618830c2),(422,p 0x8616cc5a862d25d524e61e39482c518828c2),(564,p 0x85d64c5a85ad255320e61e314824418820c2),(141,p 0x85b64c5a85ad25511ce61a314824418820c2),(281,p 0x64b5ac88e738529418c6),(282,p 0xc96b58739c294a),(282,p 0xb5ac294a)] ?_
  decide +kernel

theorem step89194 : Forces 17 181 15 [1,3,0,0,12,10,0,0,8,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e612728f34618830c2),(4,p 0x86184d5a862d25d728e610728f34618830c2),(12,p 0x86174d5a862d25d524e610728f34518828c2),(8,p 0x85b64c5a85ad255320e60e728b24418820c2),(4,p 0x1b6592d6a2288e73091c318818c2),(2,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89195 : Forces 17 181 15 [1,3,14,0,12,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step111075 : Forces 17 181 16 [1,3,0,14,12,10,0,0,8,9,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad4316932b94730939439c834618830c2),(4,p 0x430c26ad431692eb94730839439c834618830c2),(12,p 0x430ba6ad431692ea92730839439c834518828c2),(8,p 0x216d9316a16b4954c839839ca24418820c2),(4,p 0x6d964b5a88a239cc1c318818c2),(2,p 0x6d92d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step111076 : Forces 17 181 16 [1,3,15,14,12,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c26ad4316932b94730939439c8),(4,p 0x430c26ad431692eb94730839439c8),(12,p 0x430ba6ad431692ea92730839439c8),(8,p 0x216d9316a16b4954c839839ca),(4,p 0x6d964b5a88a239cc),(2,p 0x6d92d6b2239ce)] ?_
  decide +kernel

theorem step111077 : Forces 17 181 16 [1,3,0,14,12,10,15,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad254941c420c24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step111078 : Forces 17 181 16 [1,3,0,14,12,10,0,15,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 99 [(4,p 0x21861356a18b48c5a0b94730939439c834618830c2),(4,p 0x2185b316a18b48b5a0a92730839439c82c518828c2),(2,p 0x42db25ad42d692239cc24418820c2),(1,p 0x1b64b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step111079 : Forces 17 181 16 [1,3,0,14,12,10,0,0,8,9,15,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c7314358932b94730939439c834618830c2),(1429,p 0x74c63099e39cc1c318818c2),(476,p 0x318c2239ce),(476,p 0xc63039ce)] ?_
  decide +kernel

theorem step111080 : Forces 17 181 16 [1,3,0,14,12,10,0,0,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(834,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step111081 : Forces 17 181 16 [1,3,0,14,12,10,0,0,8,9,0,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89196 : Forces 17 181 15 [1,3,0,14,12,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111077⟩, step111078⟩, True.intro⟩, True.intro⟩, step111079⟩, step111080⟩, step111081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111082 : Forces 17 181 16 [1,3,0,0,12,10,14,0,8,9,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111083 : Forces 17 181 16 [1,3,15,0,12,10,14,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(10000,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step111084 : Forces 17 181 16 [1,3,0,15,12,10,14,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad254941c420c24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step111085 : Forces 17 181 16 [1,3,0,0,12,10,14,15,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x430b662d4316916b40f2c518828c2),(417,p 0x216592d6a16b48b1c318818c2),(417,p 0xeb2b96b50b1c318818c2)] ?_
  decide +kernel

theorem step111086 : Forces 17 181 16 [1,3,0,0,12,10,14,0,8,9,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step140297 : Forces 17 181 17 [1,3,0,0,12,10,14,0,8,9,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140298 : Forces 17 181 17 [1,3,16,0,12,10,14,0,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step174367 : Forces 17 181 19 [1,3,0,16,12,10,14,0,8,9,0,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step174368 : Forces 17 181 19 [1,3,18,16,12,10,14,0,8,9,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step174369 : Forces 17 181 19 [1,3,0,16,12,10,14,18,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step177262 : Forces 17 181 20 [1,3,0,16,12,10,14,0,8,9,18,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177263 : Forces 17 181 20 [1,3,19,16,12,10,14,0,8,9,18,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 50 ?_
  decide +kernel

theorem step177264 : Forces 17 181 20 [1,3,0,16,12,10,14,19,8,9,18,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 33 ?_
  decide +kernel

theorem step177265 : Forces 17 181 20 [1,3,0,16,12,10,14,0,8,9,18,15,19,6,5,2] [] Required := by
  refine collision 3 7 10 13 52 ?_
  decide +kernel

theorem step174370 : Forces 17 181 19 [1,3,0,16,12,10,14,0,8,9,18,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174371 : Forces 17 181 19 [1,3,0,16,12,10,14,0,8,9,0,15,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step163744 : Forces 17 181 18 [1,3,0,16,12,10,14,0,8,9,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174369⟩, True.intro⟩, True.intro⟩, step174370⟩, True.intro⟩, step174371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140299 : Forces 17 181 17 [1,3,0,16,12,10,14,0,8,9,0,15,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step163744
  decide +kernel

theorem step140300 : Forces 17 181 17 [1,3,0,0,12,10,14,16,8,9,0,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140301 : Forces 17 181 17 [1,3,0,0,12,10,14,0,8,9,16,15,0,6,5,2] [] Required := by
  refine priced 2499 [(111,p 0x10a0d6106ac835441a932620e2d061482933c718838c2),(278,p 0x35ad1084091c318818c2),(111,p 0x84202108),(111,p 0x2108)] ?_
  decide +kernel

theorem step140302 : Forces 17 181 17 [1,3,0,0,12,10,14,0,8,9,0,15,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step111087 : Forces 17 181 16 [1,3,0,0,12,10,14,0,8,9,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140298⟩, step140299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140300⟩, True.intro⟩, True.intro⟩, step140301⟩, True.intro⟩, step140302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111088 : Forces 17 181 16 [1,3,0,0,12,10,14,0,8,9,0,0,15,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x192d6b1084091c318818c2),(6667,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step89197 : Forces 17 181 15 [1,3,0,0,12,10,14,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111083⟩, step111084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111085⟩, True.intro⟩, True.intro⟩, step111086⟩, step111087⟩, step111088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89198 : Forces 17 181 15 [1,3,0,0,12,10,0,14,8,9,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step89199 : Forces 17 181 15 [1,3,0,0,12,10,0,0,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x430a0c58e628631265728e612728f34618830c2),(1111,p 0x1d318c2678e730b1c318818c2),(555,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step111089 : Forces 17 181 16 [1,3,0,0,12,10,0,0,8,9,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111090 : Forces 17 181 16 [1,3,15,0,12,10,0,0,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step140303 : Forces 17 181 17 [1,3,0,15,12,10,0,0,8,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step140304 : Forces 17 181 17 [1,3,16,15,12,10,0,0,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step140305 : Forces 17 181 17 [1,3,0,15,12,10,16,0,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step140306 : Forces 17 181 17 [1,3,0,15,12,10,0,16,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(454,p 0x10a0d61b316a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step140307 : Forces 17 181 17 [1,3,0,15,12,10,0,0,8,9,16,14,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835639aa32a94730939439c834618830c2),(294,p 0x109cd61544739839ca24418820c2),(1177,p 0x44739c18c6),(588,p 0x39ce)] ?_
  decide +kernel

theorem step140308 : Forces 17 181 17 [1,3,0,15,12,10,0,0,8,9,0,14,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step111091 : Forces 17 181 16 [1,3,0,15,12,10,0,0,8,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140305⟩, step140306⟩, True.intro⟩, True.intro⟩, step140307⟩, True.intro⟩, step140308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140309 : Forces 17 181 17 [1,3,0,0,12,10,15,0,8,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140310 : Forces 17 181 17 [1,3,16,0,12,10,15,0,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step174372 : Forces 17 181 19 [1,3,0,16,12,10,15,0,8,9,0,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step174373 : Forces 17 181 19 [1,3,18,16,12,10,15,0,8,9,0,14,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 37 ?_
  decide +kernel

theorem step174374 : Forces 17 181 19 [1,3,0,16,12,10,15,18,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x8506b0e9ab50c5a45ad034518828c2),(1,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step177266 : Forces 17 181 20 [1,3,0,16,12,10,15,0,8,9,18,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177267 : Forces 17 181 20 [1,3,19,16,12,10,15,0,8,9,18,14,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step177268 : Forces 17 181 20 [1,3,0,16,12,10,15,19,8,9,18,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step177269 : Forces 17 181 20 [1,3,0,16,12,10,15,0,8,9,18,14,19,6,5,2] [] Required := by
  refine collision 10 12 12 16 32 ?_
  decide +kernel

theorem step174375 : Forces 17 181 19 [1,3,0,16,12,10,15,0,8,9,18,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174376 : Forces 17 181 19 [1,3,0,16,12,10,15,0,8,9,0,14,18,6,5,2] [] Required := by
  refine collision 3 6 11 14 38 ?_
  decide +kernel

theorem step163745 : Forces 17 181 18 [1,3,0,16,12,10,15,0,8,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174374⟩, True.intro⟩, True.intro⟩, step174375⟩, True.intro⟩, step174376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140311 : Forces 17 181 17 [1,3,0,16,12,10,15,0,8,9,0,14,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step163745
  decide +kernel

theorem step140312 : Forces 17 181 17 [1,3,0,0,12,10,15,16,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(926,p 0x2141ac3662d4316916b40f2c518828c2),(185,p 0x109ad6192d6a16b48b1c318818c2),(370,p 0xe6b4b96b5091c318818c2),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step140313 : Forces 17 181 17 [1,3,0,0,12,10,15,0,8,9,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140314 : Forces 17 181 17 [1,3,0,0,12,10,15,0,8,9,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step111092 : Forces 17 181 16 [1,3,0,0,12,10,15,0,8,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140310⟩, step140311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140312⟩, True.intro⟩, True.intro⟩, step140313⟩, True.intro⟩, step140314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111093 : Forces 17 181 16 [1,3,0,0,12,10,0,15,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(430,p 0x2141ac426ad4316918b41728e612728f34618830c2),(215,p 0x2141ac3a62d4316916b41524e610728f2c518828c2),(215,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(323,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111094 : Forces 17 181 16 [1,3,0,0,12,10,0,0,8,9,15,14,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a86b5265728e612728f34618830c2),(323,p 0xd6b488e73891c318818c2),(645,p 0x111ce71218c6),(645,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step111095 : Forces 17 181 16 [1,3,0,0,12,10,0,0,8,9,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89200 : Forces 17 181 15 [1,3,0,0,12,10,0,0,8,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111090⟩, step111091⟩, True.intro⟩, True.intro⟩, step111092⟩, step111093⟩, True.intro⟩, True.intro⟩, step111094⟩, True.intro⟩, step111095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89201 : Forces 17 181 15 [1,3,0,0,12,10,0,0,8,9,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a862d25d524e610728f34518828c2),(1,p 0x6572d6a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71528 : Forces 17 181 14 [1,3,0,0,12,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89195⟩, step89196⟩, True.intro⟩, True.intro⟩, step89197⟩, step89198⟩, True.intro⟩, True.intro⟩, step89199⟩, step89200⟩, step89201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53102 : Forces 17 181 13 [1,3,0,0,12,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71528
  decide +kernel

theorem step53103 : Forces 17 181 13 [1,3,0,0,0,10,12,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(175,p 0x8618505a87ad264c41c5a0c5533c718838c2),(1053,p 0x85d64c5a85ad254941c420c3cd24418820c2),(351,p 0x6d95cb5a842103491c318818c2),(175,p 0x192d6b162108),(351,p 0xc630294a),(176,p 0x6318)] ?_
  decide +kernel

theorem step53104 : Forces 17 181 13 [1,3,0,0,0,10,0,12,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x86184d5a862d231682e51cc4cf34618830c2),(667,p 0x42eb262d42d692641cc3cd24418820c2),(222,p 0x6d95cb5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step53105 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,9,12,0,0,6,5,2] [] Required := by
  refine priced 303 [(4,p 0x861418b20c50e624cae59cc4cf34618830c2),(6,p 0x861418b1cc50d624cae51cc4cf34618830c2),(20,p 0x42d98c58c628aa641cc3cd24418820c2),(2,p 0x42d98c58c628aa239cc34b24418820c2),(14,p 0x1d64c62c99e39cc34b1c318818c2),(3,p 0x1b318c2239ce2c91c318818c2),(12,p 0x63181ce7162108)] ?_
  decide +kernel

theorem step53106 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,9,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x8506b0c98b50c5a4aa641cc3cd24418820c2),(2,p 0x5ad644739c59218c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step53107 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,9,0,0,12,6,5,2] [] Required := by
  refine priced 10009 [(152,p 0x430a0b5105a4cae51cc4cf34618830c2),(151,p 0x4309ab50c5a4baa51cc4cf34618830c2),(152,p 0x4309ab50c5a4baa51cc44f34618830c2),(606,p 0x3ac96b50b5a4aa641cc3cd24418820c2),(151,p 0x1964b5a89a239cc34b1c318818c2),(152,p 0x195cb5a88a239cc3491c318818c2)] ?_
  decide +kernel

theorem step28779 : Forces 17 181 12 [1,3,0,0,0,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53100⟩, step53101⟩, step53102⟩, True.intro⟩, step53103⟩, step53104⟩, True.intro⟩, True.intro⟩, step53105⟩, step53106⟩, step53107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11887 : Forces 17 181 11 [1,3,0,0,0,10,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28779
  decide +kernel

end Pure17L181
