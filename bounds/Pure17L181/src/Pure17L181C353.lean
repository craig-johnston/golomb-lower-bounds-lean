import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39421 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39422 : Forces 17 181 13 [1,3,12,0,0,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78482 : Forces 17 181 15 [1,3,0,12,0,6,0,0,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78483 : Forces 17 181 15 [1,3,14,12,0,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78484 : Forces 17 181 15 [1,3,0,12,14,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2141ac426ad4316932b94730939439c834618830c2),(521,p 0x2141ac426ad431692eb94730839439c834618830c2),(208,p 0x2141ac3662d431692ea94730839439c834618830c2),(104,p 0x39ce)] ?_
  decide +kernel

theorem step123216 : Forces 17 181 17 [1,3,0,12,0,6,14,0,11,10,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123217 : Forces 17 181 17 [1,3,16,12,0,6,14,0,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step123218 : Forces 17 181 17 [1,3,0,12,16,6,14,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step151960 : Forces 17 181 18 [1,3,0,12,0,6,14,16,11,10,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step151961 : Forces 17 181 18 [1,3,17,12,0,6,14,16,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step151962 : Forces 17 181 18 [1,3,0,12,17,6,14,16,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step151963 : Forces 17 181 18 [1,3,0,12,0,6,14,16,11,10,17,9,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step151964 : Forces 17 181 18 [1,3,0,12,0,6,14,16,11,10,0,9,17,8,5,2] [] Required := by
  refine collision 6 8 12 15 30 ?_
  decide +kernel

theorem step123219 : Forces 17 181 17 [1,3,0,12,0,6,14,16,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151961⟩, True.intro⟩, step151962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151963⟩, True.intro⟩, step151964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151965 : Forces 17 181 18 [1,3,0,12,0,6,14,0,11,10,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151966 : Forces 17 181 18 [1,3,17,12,0,6,14,0,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step151967 : Forces 17 181 18 [1,3,0,12,17,6,14,0,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 3 6 9 12 35 ?_
  decide +kernel

theorem step151968 : Forces 17 181 18 [1,3,0,12,0,6,14,17,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step151969 : Forces 17 181 18 [1,3,0,12,0,6,14,0,11,10,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step123220 : Forces 17 181 17 [1,3,0,12,0,6,14,0,11,10,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151966⟩, True.intro⟩, step151967⟩, True.intro⟩, True.intro⟩, step151968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123221 : Forces 17 181 17 [1,3,0,12,0,6,14,0,11,10,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97970 : Forces 17 181 16 [1,3,0,12,0,6,14,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123217⟩, True.intro⟩, step123218⟩, True.intro⟩, True.intro⟩, step123219⟩, True.intro⟩, True.intro⟩, step123220⟩, True.intro⟩, step123221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78485 : Forces 17 181 15 [1,3,0,12,0,6,14,0,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97970
  decide +kernel

theorem step78486 : Forces 17 181 15 [1,3,0,12,0,6,0,14,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a16b49320e61e314824418820c2),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78487 : Forces 17 181 15 [1,3,0,12,0,6,0,0,11,10,14,9,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78488 : Forces 17 181 15 [1,3,0,12,0,6,0,0,11,10,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61809 : Forces 17 181 14 [1,3,0,12,0,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78483⟩, True.intro⟩, step78484⟩, True.intro⟩, step78485⟩, step78486⟩, True.intro⟩, True.intro⟩, step78487⟩, True.intro⟩, step78488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39423 : Forces 17 181 13 [1,3,0,12,0,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61809
  decide +kernel

theorem step39424 : Forces 17 181 13 [1,3,0,0,12,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step78489 : Forces 17 181 15 [1,3,0,0,0,6,12,0,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78490 : Forces 17 181 15 [1,3,14,0,0,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step123222 : Forces 17 181 17 [1,3,0,14,0,6,12,0,11,10,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123223 : Forces 17 181 17 [1,3,16,14,0,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step123224 : Forces 17 181 17 [1,3,0,14,16,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123225 : Forces 17 181 17 [1,3,0,14,0,6,12,16,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(196,p 0x10a0d621416a1cb48c5a062ce31662a49483c718838c2),(196,p 0x4283586cc5a862d22d682239482c518828c2),(784,p 0x2139ac3262d42d691e314824418820c2),(197,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step151970 : Forces 17 181 18 [1,3,0,14,0,6,12,0,11,10,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151971 : Forces 17 181 18 [1,3,17,14,0,6,12,0,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step151972 : Forces 17 181 18 [1,3,0,14,17,6,12,0,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step151973 : Forces 17 181 18 [1,3,0,14,0,6,12,17,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step151974 : Forces 17 181 18 [1,3,0,14,0,6,12,0,11,10,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step123226 : Forces 17 181 17 [1,3,0,14,0,6,12,0,11,10,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151971⟩, True.intro⟩, step151972⟩, True.intro⟩, True.intro⟩, step151973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123227 : Forces 17 181 17 [1,3,0,14,0,6,12,0,11,10,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97971 : Forces 17 181 16 [1,3,0,14,0,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123223⟩, True.intro⟩, step123224⟩, True.intro⟩, True.intro⟩, step123225⟩, True.intro⟩, True.intro⟩, step123226⟩, True.intro⟩, step123227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78491 : Forces 17 181 15 [1,3,0,14,0,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97971
  decide +kernel

theorem step78492 : Forces 17 181 15 [1,3,0,0,14,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(379,p 0x2141ac4282d43569325a0e2d061482933c718838c2),(151,p 0x2141ac3e6ad431692e520e290612828f34618830c2),(76,p 0x2141ac3662d42d692a520e250610828f24418820c2),(379,p 0x735a2d6b1084091c318818c2),(303,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step78493 : Forces 17 181 15 [1,3,0,0,0,6,12,14,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78494 : Forces 17 181 15 [1,3,0,0,0,6,12,0,11,10,14,9,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78495 : Forces 17 181 15 [1,3,0,0,0,6,12,0,11,10,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61810 : Forces 17 181 14 [1,3,0,0,0,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78490⟩, step78491⟩, step78492⟩, True.intro⟩, True.intro⟩, step78493⟩, True.intro⟩, True.intro⟩, step78494⟩, True.intro⟩, step78495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39425 : Forces 17 181 13 [1,3,0,0,0,6,12,0,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61810
  decide +kernel

theorem step78496 : Forces 17 181 15 [1,3,0,0,0,6,0,12,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step78497 : Forces 17 181 15 [1,3,14,0,0,6,0,12,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316918b41528e62278c41862083102),(1333,p 0x35ad16b58f1ce6162108)] ?_
  decide +kernel

theorem step78498 : Forces 17 181 15 [1,3,0,14,0,6,0,12,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(364,p 0x2141ac426ad4316918b41728e626394834618830c2),(181,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(364,p 0x109cd619316a16b49320e61e314824418820c2),(182,p 0x109cd619316a16b49320e61a314824418820c2),(182,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step78499 : Forces 17 181 15 [1,3,0,0,14,6,0,12,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 147 [(8,p 0x2141ac426ad4316918b41728e612728f34618830c2),(2,p 0x2141ac3a6ad4316916b41528e612728f34618830c2),(2,p 0x10a0d619316a16b49320e60e728d24418820c2),(1,p 0x1ad68b5ac88e73091c318818c2),(4,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step78500 : Forces 17 181 15 [1,3,0,0,0,6,14,12,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78501 : Forces 17 181 15 [1,3,0,0,0,6,0,12,11,10,14,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step78502 : Forces 17 181 15 [1,3,0,0,0,6,0,12,11,10,0,9,14,8,5,2] [] Required := by
  refine collision 7 9 11 13 23 ?_
  decide +kernel

theorem step61811 : Forces 17 181 14 [1,3,0,0,0,6,0,12,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78497⟩, step78498⟩, step78499⟩, True.intro⟩, step78500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78501⟩, True.intro⟩, step78502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39426 : Forces 17 181 13 [1,3,0,0,0,6,0,12,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61811
  decide +kernel

theorem step39427 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step39428 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step20215 : Forces 17 181 12 [1,3,0,0,0,6,0,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step39421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39422⟩, step39423⟩, step39424⟩, True.intro⟩, step39425⟩, step39426⟩, True.intro⟩, True.intro⟩, step39427⟩, True.intro⟩, step39428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20216 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,10,11,9,0,8,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc45134618830c2),(666,p 0x2689e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step20217 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8361 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 9997 [(63,p 0x10a0d6106ad0b6cb259cc4d13c718838c2),(143,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(80,p 0x10a0d6106acdb2cae51cc4cf34618830c2),(143,p 0x10a0d6106acdb2cae51cc44f34618830c2),(269,p 0x10a0d6106acdb2bae51cc44f34618830c2),(48,p 0x109ed60d6accaeaa649cc3cd24418820c2),(143,p 0xd6b4aa689e39cc2c91c318818c2),(95,p 0x2a9a278e73091c318818c2),(143,p 0xaa688e73891c318818c2)] ?_
  decide +kernel

theorem step8362 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db2cae51cc4cf34618830c2),(4,p 0x42db2bae51cc44f34618830c2),(12,p 0x3adb2baa49cc44f34518828c2),(8,p 0x32caeaa641cc3cb24418820c2),(4,p 0x32baa8a239cc3491c318818c2),(2,p 0xbaa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3276 : Forces 17 181 10 [1,3,0,0,0,6,0,0,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(135,p 0x10c2db2bae51cc4cf34618830c2),(336,p 0x10c2db2bae51cc44f34618830c2),(135,p 0x10c2db2baa51cc44f34618830c2),(135,p 0x10b6caeaa649cc3cd24418820c2),(67,p 0xdb2caeaa641cc3cb24418820c2),(135,p 0xdb2baeaa641cc3cb24418820c2),(67,p 0xcb2baaaa239cc34b1c318818c2),(67,p 0xcb2baa8a239cc3491c318818c2),(68,p 0xcaebaa89e39cc3491c318818c2),(33,p 0x32baa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step2002 : Forces 17 181 9 [1,3,0,0,0,0,6,0,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 282 [(4,p 0x10c30c2db2c9683954cf34618830c2),(4,p 0x10c30c2db2b96839544f34618830c2),(12,p 0x10c30badb2b94839344f34518828c2),(8,p 0x10c2db2caea9283913cb24418820c2),(4,p 0x10b6cb2baa890838f3491c318818c2),(2,p 0x42db2baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3277 : Forces 17 181 10 [1,3,8,0,0,0,6,0,0,0,0,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x8618616d964b41caa678c41862083102),(4,p 0x8618616d95cb41caa278c41862083102),(12,p 0x86185d6d95ca41c9a278c41852082902),(8,p 0x8616d965754941c89e58841842082102),(4,p 0x85b6595d544841c79a2108),(2,p 0x216d95d54c84206962108)] ?_
  decide +kernel

theorem step3278 : Forces 17 181 10 [1,3,8,9,0,0,6,0,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(233,p 0x430c30badb2620e5531ca40e51872883942),(25,p 0x430c30badb25a0e5531ca40e51872883942),(56,p 0x430c30badae5a0e5531ca40e51872883942),(26,p 0x430c30bacae5a0e5531ca40e51872883942),(213,p 0x430c2db2baa520e4d114a40a51852882942),(89,p 0x430badb2baa4a0e44f14a40a51852882942),(138,p 0x10c2eb6caea9283913c52902946),(88,p 0x10c2db6caea9283913c52902946),(126,p 0x8616d965754941c89e2948),(163,p 0x216d965755121071e294a),(51,p 0x216d95d74d121071e294a),(50,p 0x216d95d54d121071e294a)] ?_
  decide +kernel

theorem step8363 : Forces 17 181 11 [1,3,8,0,9,0,6,0,0,0,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c30b6cb25a0e54931478c41862083102),(4,p 0x430c30b6cae5a0e54831478c41862083102),(12,p 0x430c2eb6cae520e4c831478c41852082902),(8,p 0x430b6cb2baa4a0e44731458841842082102),(4,p 0x42db2caeaa2420e3c63142108),(2,p 0x42db2baa99084063182108)] ?_
  decide +kernel

theorem step8364 : Forces 17 181 11 [1,3,8,10,9,0,6,0,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2186185b6592d072a498a1cc40c61863083182),(4,p 0x2186185b6572d072a418a1cc40c61863083182),(12,p 0x86185d6d95ca41c99062873103186),(8,p 0x2185b6595d5250722398a),(4,p 0x216d965755121071e318a),(2,p 0x216d95d54c8420318c)] ?_
  decide +kernel

theorem step8365 : Forces 17 181 11 [1,3,8,0,9,10,6,0,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(147,p 0x2186185b6d72d0714830a41488e41872083902),(147,p 0x2186185b6572d0714830841478c41862083102),(147,p 0x2186175b6572d0714830841478c41862083102),(294,p 0x2186175b657290712830841478c41852082902),(147,p 0x85b6595d544841c2108),(294,p 0x216d95d54c84202108),(736,p 0x1d35ad2eaa64210)] ?_
  decide +kernel

theorem step8366 : Forces 17 181 11 [1,3,8,0,9,0,6,10,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10009 [(40,p 0x218618616cc4a0624e5ca31489041882084102),(474,p 0x2186175b64b4a0524e4c831478c41852082902),(79,p 0x2185d6d95ca4a0524e4c831478c41852082902),(356,p 0x2185b6d95ca4a0524e44831458a41852082902),(276,p 0x10b6caea9294863182108),(1147,p 0x75b6575494a4318c)] ?_
  decide +kernel

theorem step61812 : Forces 17 181 14 [1,3,8,0,9,0,6,0,10,0,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186185b3149325a0e54931478c41862083102),(4,p 0x2186185b31492e5a0e54831478c41862083102),(12,p 0x2186175b31492e520e4c831478c41852082902),(8,p 0x2185b6592d492a4a0e44731458841842082102),(4,p 0x216d9657294922420e3c63142108),(2,p 0x85b657294a1084063182108)] ?_
  decide +kernel

theorem step61813 : Forces 17 181 14 [1,3,8,13,9,0,6,0,10,0,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c2d98a4992d072a498a1cc40c61863083182),(4,p 0x10c30c2d98a4972d072a418a1cc40c61863083182),(12,p 0x430c2eb662925ca41c99062873103186),(8,p 0x10c2db2c96a495250722398a),(4,p 0x10b6cb2b94a49121071e318a),(2,p 0x42db2b94a508420318c)] ?_
  decide +kernel

theorem step61814 : Forces 17 181 14 [1,3,8,0,9,13,6,0,10,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x10c30c2d9aa4972d0714830a41488e41872083902),(1053,p 0x42db2baa529244841c2108),(526,p 0x1d35ad2e5294)] ?_
  decide +kernel

theorem step61815 : Forces 17 181 14 [1,3,8,0,9,0,6,13,10,0,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x10c30b6c98a48b520528e54931478e41862083102),(833,p 0x10c30b6c98a48b520528e4c831468a41852082902),(76,p 0x8616d95ca524529044731458841842082102),(681,p 0x1d6d95ca528318c)] ?_
  decide +kernel

theorem step78503 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,13,0,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step78504 : Forces 17 181 15 [1,3,8,14,9,0,6,0,10,13,0,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step78505 : Forces 17 181 15 [1,3,8,0,9,14,6,0,10,13,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step78506 : Forces 17 181 15 [1,3,8,0,9,0,6,14,10,13,0,0,0,0,5,2] [] Required := by
  refine priced 5001 [(156,p 0x86185b356a18b48b5a05ace54931478e41862083102),(313,p 0x2185f6cc5a85ad24c831468a41852082902),(156,p 0x7db64b5ac318c),(781,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step97972 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,13,14,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step97973 : Forces 17 181 16 [1,3,8,15,9,0,6,0,10,13,14,0,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step97974 : Forces 17 181 16 [1,3,8,0,9,15,6,0,10,13,14,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316358a1ac4972d0714830a41478e41872083902),(2,p 0x1d6cc6304210)] ?_
  decide +kernel

theorem step97975 : Forces 17 181 16 [1,3,8,0,9,0,6,15,10,13,14,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c62863124c831468a41852082902),(1,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step97976 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,13,14,15,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x430a0d6106ac6b5435a9325a0e54931478e41872083902),(536,p 0x10c2735835ab2a520e44731458a41852082902),(1250,p 0xe9ad688420318c)] ?_
  decide +kernel

theorem step97977 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,13,14,0,15,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x42839a85062c6b1435892e5a0e54931478e41872083902),(244,p 0x42839a84d62c631431892e520e4c831468a41852082902),(488,p 0x2141cd3a6b16318a2a4a0e44731458a41852082902),(1463,p 0x39ce18c608420318c)] ?_
  decide +kernel

theorem step123228 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,13,14,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step123229 : Forces 17 181 17 [1,3,8,16,9,0,6,0,10,13,14,0,0,15,5,2] [] Required := by
  refine collision 1 4 9 11 27 ?_
  decide +kernel

theorem step123230 : Forces 17 181 17 [1,3,8,0,9,16,6,0,10,13,14,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step123231 : Forces 17 181 17 [1,3,8,0,9,0,6,16,10,13,14,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step151975 : Forces 17 181 18 [1,3,8,0,9,0,6,0,10,13,14,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step151976 : Forces 17 181 18 [1,3,8,17,9,0,6,0,10,13,14,16,0,15,5,2] [] Required := by
  refine collision 1 5 8 11 37 ?_
  decide +kernel

theorem step151977 : Forces 17 181 18 [1,3,8,0,9,17,6,0,10,13,14,16,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step151978 : Forces 17 181 18 [1,3,8,0,9,0,6,17,10,13,14,16,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step151979 : Forces 17 181 18 [1,3,8,0,9,0,6,0,10,13,14,16,17,15,5,2] [] Required := by
  refine collision 8 11 12 15 37 ?_
  decide +kernel

theorem step123232 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,13,14,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step151975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151976⟩, True.intro⟩, step151977⟩, True.intro⟩, step151978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123233 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,13,14,0,16,15,5,2] [] Required := by
  refine priced 10008 [(313,p 0x85062c6b1435892e5a0e54931478e41872083902),(625,p 0x3a6b16318a2a520e44731458a41852082902),(1562,p 0x18c608420318c)] ?_
  decide +kernel

theorem step97978 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,13,14,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step123228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123229⟩, True.intro⟩, step123230⟩, True.intro⟩, step123231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123232⟩, step123233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78507 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,13,14,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step97972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97973⟩, True.intro⟩, step97974⟩, True.intro⟩, step97975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97976⟩, step97977⟩, step97978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78508 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,13,0,14,0,0,5,2] [] Required := by
  refine priced 10004 [(147,p 0x86141ac426ad435692e5a0e54931478e41872083902),(74,p 0x86141ac3a6ad431692e5a0e54931478e41862083102),(735,p 0x86141ac3662d431692a520e4c831468a41852082902),(515,p 0x1d35ad16b588420318c)] ?_
  decide +kernel

theorem step78509 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,13,0,0,14,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x8507350c26ad435692e5a0e54931478e41872083902),(656,p 0x8507350b662d431692a520e4c831468a41852082902),(164,p 0x850734eb662d42d692a520e44731468a41852082902),(819,p 0xe738c96b588420318c),(164,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step78510 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,13,0,0,0,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x42db262d42d692a4a0e44731458a41852082902),(2,p 0x36c96b588420318c),(1,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step61816 : Forces 17 181 14 [1,3,8,0,9,0,6,0,10,13,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78504⟩, True.intro⟩, step78505⟩, True.intro⟩, step78506⟩, True.intro⟩, True.intro⟩, step78507⟩, step78508⟩, step78509⟩, step78510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78511 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,0,13,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step78512 : Forces 17 181 15 [1,3,8,14,9,0,6,0,10,0,13,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step78513 : Forces 17 181 15 [1,3,8,0,9,14,6,0,10,0,13,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x86185062cd98a4972d0714830941478e41872083902),(2,p 0x3ed98c60a5284210)] ?_
  decide +kernel

theorem step78514 : Forces 17 181 15 [1,3,8,0,9,0,6,14,10,0,13,0,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x86185062cd98a48c5205a8e54931478c41862083102),(645,p 0x86174d62cc96a48a520528e4c831468a41852082902),(322,p 0x3ed98c60a528318c),(968,p 0x1d6cc6305294)] ?_
  decide +kernel

theorem step97979 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,14,13,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step97980 : Forces 17 181 16 [1,3,8,15,9,0,6,0,10,14,13,0,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step97981 : Forces 17 181 16 [1,3,8,0,9,15,6,0,10,14,13,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step97982 : Forces 17 181 16 [1,3,8,0,9,0,6,15,10,14,13,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c62863124c831468a41852082902),(1,p 0x1d6cc630318c),(1,p 0xeb66318)] ?_
  decide +kernel

theorem step97983 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,14,13,15,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x430a0d6106ac6b5435a9325a0e54931478e41872083902),(536,p 0x10c2735835ab2a520e44731458a41852082902),(1250,p 0xe9ad688420318c)] ?_
  decide +kernel

theorem step97984 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,14,13,0,15,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x42839a85062c6b1435892e5a0e54931478e41872083902),(244,p 0x42839a84d62c631431892e520e4c831468a41852082902),(488,p 0x2141cd3a6b16318a2a4a0e44731458a41852082902),(1463,p 0x39ce18c608420318c)] ?_
  decide +kernel

theorem step123234 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,14,13,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step123235 : Forces 17 181 17 [1,3,8,16,9,0,6,0,10,14,13,0,0,15,5,2] [] Required := by
  refine collision 1 4 9 11 27 ?_
  decide +kernel

theorem step123236 : Forces 17 181 17 [1,3,8,0,9,16,6,0,10,14,13,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step123237 : Forces 17 181 17 [1,3,8,0,9,0,6,16,10,14,13,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step151980 : Forces 17 181 18 [1,3,8,0,9,0,6,0,10,14,13,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step151981 : Forces 17 181 18 [1,3,8,17,9,0,6,0,10,14,13,16,0,15,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step151982 : Forces 17 181 18 [1,3,8,0,9,17,6,0,10,14,13,16,0,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab1ad5172d0714830941478e41872083902),(3,p 0xd6b44210)] ?_
  decide +kernel

theorem step151983 : Forces 17 181 18 [1,3,8,0,9,0,6,17,10,14,13,16,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step151984 : Forces 17 181 18 [1,3,8,0,9,0,6,0,10,14,13,16,17,15,5,2] [] Required := by
  refine collision 8 11 12 15 37 ?_
  decide +kernel

theorem step123238 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,14,13,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step151980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151981⟩, True.intro⟩, step151982⟩, True.intro⟩, step151983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123239 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,14,13,0,16,15,5,2] [] Required := by
  refine priced 10008 [(313,p 0x85062c6b1435892e5a0e54931478e41872083902),(625,p 0x3a6b16318a2a520e44731458a41852082902),(1562,p 0x18c608420318c)] ?_
  decide +kernel

theorem step97985 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,14,13,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step123234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123235⟩, True.intro⟩, step123236⟩, True.intro⟩, step123237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123238⟩, step123239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78515 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,14,13,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step97979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97980⟩, True.intro⟩, step97981⟩, True.intro⟩, step97982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97983⟩, step97984⟩, step97985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97986 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,0,13,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step97987 : Forces 17 181 16 [1,3,8,15,9,0,6,0,10,0,13,14,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step97988 : Forces 17 181 16 [1,3,8,0,9,15,6,0,10,0,13,14,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd98a4972d0714830941478e41872083902),(3,p 0xe9ad68a5284210),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step97989 : Forces 17 181 16 [1,3,8,0,9,0,6,15,10,0,13,14,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x4309ed60d6acc98a48b520528e4c831468a41852082902),(384,p 0x4309ed60d6acc96a48a520528e4c831468a41852082902),(385,p 0x4309cd60d6acc96a48a520528e4c831458a41852082902),(1154,p 0xe9ad68a528318c)] ?_
  decide +kernel

theorem step123240 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,15,13,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123241 : Forces 17 181 17 [1,3,8,16,9,0,6,0,10,15,13,14,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step123242 : Forces 17 181 17 [1,3,8,0,9,16,6,0,10,15,13,14,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step123243 : Forces 17 181 17 [1,3,8,0,9,0,6,16,10,15,13,14,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x86141ac20d58d6a86b5254931478e41872083902),(697,p 0x218506b06b564c831468a41852082902),(465,p 0x74d6b4318c)] ?_
  decide +kernel

theorem step123244 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,15,13,14,16,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x850734839841cb325a0e54931478e41872083902),(697,p 0x42839a41cc2a520e4c831468a41852082902),(465,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step151985 : Forces 17 181 18 [1,3,8,0,9,0,6,0,10,15,13,14,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step151986 : Forces 17 181 18 [1,3,8,17,9,0,6,0,10,15,13,14,0,16,5,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step151987 : Forces 17 181 18 [1,3,8,0,9,17,6,0,10,15,13,14,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step151988 : Forces 17 181 18 [1,3,8,0,9,0,6,17,10,15,13,14,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step151989 : Forces 17 181 18 [1,3,8,0,9,0,6,0,10,15,13,14,17,16,5,2] [] Required := by
  refine collision 8 11 12 15 38 ?_
  decide +kernel

theorem step123245 : Forces 17 181 17 [1,3,8,0,9,0,6,0,10,15,13,14,0,16,5,2] [] Required := by
  refine splitGap ?_ step151985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151986⟩, True.intro⟩, step151987⟩, True.intro⟩, step151988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97990 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,15,13,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step123240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123241⟩, True.intro⟩, step123242⟩, True.intro⟩, step123243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123244⟩, step123245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97991 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,0,13,14,15,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x42839a41cc20e59b3549325a0e54931478e41872083902),(697,p 0x2141cd20e61931492a520e4c831468a41852082902),(465,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step97992 : Forces 17 181 16 [1,3,8,0,9,0,6,0,10,0,13,14,0,15,5,2] [] Required := by
  refine priced 10002 [(233,p 0x2141ac20d59b3549325a0e54931478e41872083902),(697,p 0x2141ac1ad59931492a520e4c831468a41852082902),(465,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step78516 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,0,13,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step97986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97987⟩, True.intro⟩, step97988⟩, True.intro⟩, step97989⟩, True.intro⟩, step97990⟩, True.intro⟩, True.intro⟩, step97991⟩, step97992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78517 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,0,13,0,14,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x8507350a0c59b35492e5a0e54931478e41872083902),(294,p 0x85073509ac59931492e520e4c831478a41852082902),(490,p 0x850734e9ac5992d492a4a0e44731458a41852082902),(1569,p 0x739c318c14a508420318c)] ?_
  decide +kernel

theorem step78518 : Forces 17 181 15 [1,3,8,0,9,0,6,0,10,0,13,0,0,14,5,2] [] Required := by
  refine priced 10000 [(208,p 0x430a0c59b31492e5a0e54931478e41872083902),(417,p 0x42e9ac5992d492a4a0e44731458a41852082902),(417,p 0x42d98c5992d492a4a0e44731458a41852082902),(2291,p 0x1b318c14a508420318c),(209,p 0xc6305294)] ?_
  decide +kernel

theorem step61817 : Forces 17 181 14 [1,3,8,0,9,0,6,0,10,0,13,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78512⟩, True.intro⟩, step78513⟩, True.intro⟩, step78514⟩, True.intro⟩, step78515⟩, True.intro⟩, step78516⟩, step78517⟩, step78518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61818 : Forces 17 181 14 [1,3,8,0,9,0,6,0,10,0,0,13,0,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x10c2835885b3549325a0e54931478e41872083902),(820,p 0x10c283586d931492a520e4c831468a41852082902),(327,p 0x74d6b4b94a508420318c),(328,p 0x739c5ca528318c)] ?_
  decide +kernel

theorem step61819 : Forces 17 181 14 [1,3,8,0,9,0,6,0,10,0,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(283,p 0x10a0e6a185b35492e5a0e54931478e41872083902),(189,p 0x10a0e6a16d92d492a520e4c831468a41852082902),(471,p 0x10a0e69d6d92d492a520e44731458a41852082902),(1321,p 0x39ce32b94a508420318c),(283,p 0xe738cae5294),(95,p 0xcae5294)] ?_
  decide +kernel

theorem step61820 : Forces 17 181 14 [1,3,8,0,9,0,6,0,10,0,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b657294a1084063182108)] ?_
  decide +kernel

theorem step39429 : Forces 17 181 13 [1,3,8,0,9,0,6,0,10,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61813⟩, True.intro⟩, step61814⟩, True.intro⟩, step61815⟩, True.intro⟩, step61816⟩, step61817⟩, step61818⟩, step61819⟩, step61820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20218 : Forces 17 181 12 [1,3,8,0,9,0,6,0,10,0,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39429
  decide +kernel

theorem step8367 : Forces 17 181 11 [1,3,8,0,9,0,6,0,10,0,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20218
  decide +kernel

end Pure17L181
