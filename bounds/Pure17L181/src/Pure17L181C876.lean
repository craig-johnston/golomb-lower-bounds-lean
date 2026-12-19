import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step51513 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step51514 : Forces 17 181 13 [1,3,12,0,0,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step70959 : Forces 17 181 14 [1,3,0,12,0,10,0,0,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step70960 : Forces 17 181 14 [1,3,13,12,0,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70961 : Forces 17 181 14 [1,3,0,12,13,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(152,p 0x2141ac4272d4356932b94730939441c83c718838c2),(212,p 0x2141ac426ad4316932b94730939439c834618830c2),(151,p 0x2141ac426ad4316932a94730939439c834618830c2),(137,p 0x2141ac3a6ad431692ea92730839439c834618830c2),(30,p 0x2141ac3662d431692ea92730839439c834618830c2),(76,p 0x2141ac3662d431692ea92730839439c834518828c2),(60,p 0x2141ac3662d431692a990730739439c834518828c2)] ?_
  decide +kernel

theorem step106673 : Forces 17 181 16 [1,3,0,12,0,10,13,0,11,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106674 : Forces 17 181 16 [1,3,15,12,0,10,13,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step106675 : Forces 17 181 16 [1,3,0,12,15,10,13,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 102 [(4,p 0x10a0d621396a1ab4992d0714830941442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step106676 : Forces 17 181 16 [1,3,0,12,0,10,13,15,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a862d2316822394834518828c2),(1,p 0x4283586cc5a862d22d681e39482c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step106677 : Forces 17 181 16 [1,3,0,12,0,10,13,0,11,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step106678 : Forces 17 181 16 [1,3,0,12,0,10,13,0,11,8,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86460 : Forces 17 181 15 [1,3,0,12,0,10,13,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106674⟩, True.intro⟩, step106675⟩, True.intro⟩, True.intro⟩, step106676⟩, True.intro⟩, True.intro⟩, step106677⟩, True.intro⟩, step106678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70962 : Forces 17 181 14 [1,3,0,12,0,10,13,0,11,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86460
  decide +kernel

theorem step70963 : Forces 17 181 14 [1,3,0,12,0,10,0,13,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step70964 : Forces 17 181 14 [1,3,0,12,0,10,0,0,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step70965 : Forces 17 181 14 [1,3,0,12,0,10,0,0,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step51515 : Forces 17 181 13 [1,3,0,12,0,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70960⟩, True.intro⟩, step70961⟩, True.intro⟩, step70962⟩, step70963⟩, True.intro⟩, True.intro⟩, step70964⟩, True.intro⟩, step70965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51516 : Forces 17 181 13 [1,3,0,0,12,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835884d5a862d265528e612728f34618830c2),(370,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step70966 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step70967 : Forces 17 181 14 [1,3,13,0,0,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106679 : Forces 17 181 16 [1,3,0,13,0,10,12,0,11,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106680 : Forces 17 181 16 [1,3,15,13,0,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step106681 : Forces 17 181 16 [1,3,0,13,15,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 102 [(4,p 0x10a0d621396a1ab4992d0714830941442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step106682 : Forces 17 181 16 [1,3,0,13,0,10,12,15,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a862d2316822394834518828c2),(1,p 0x4283586cc5a862d22d681e39482c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step106683 : Forces 17 181 16 [1,3,0,13,0,10,12,0,11,8,15,6,0,9,5,2] [] Required := by
  refine priced 9999 [(417,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(59,p 0x8506b0835635aa32520e290622394834618830c2),(238,p 0x42835835ab2a4a0e25061e314824418820c2),(536,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step106684 : Forces 17 181 16 [1,3,0,13,0,10,12,0,11,8,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86461 : Forces 17 181 15 [1,3,0,13,0,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106680⟩, True.intro⟩, step106681⟩, True.intro⟩, True.intro⟩, step106682⟩, True.intro⟩, True.intro⟩, step106683⟩, True.intro⟩, step106684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70968 : Forces 17 181 14 [1,3,0,13,0,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86461
  decide +kernel

theorem step70969 : Forces 17 181 14 [1,3,0,0,13,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4282d4396932620e29061482913c718838c2),(351,p 0x2141ac3662d431692a520e290610828f2c518828c2),(526,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step70970 : Forces 17 181 14 [1,3,0,0,0,10,12,13,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70971 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step70972 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step51517 : Forces 17 181 13 [1,3,0,0,0,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70967⟩, step70968⟩, step70969⟩, True.intro⟩, True.intro⟩, step70970⟩, True.intro⟩, True.intro⟩, step70971⟩, True.intro⟩, step70972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51518 : Forces 17 181 13 [1,3,0,0,0,10,0,12,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step51519 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x42835841ab20d5106a4db261cc4d13c718838c2),(385,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(128,p 0x2141ac20d58d6a8bae51cc44f34618830c2),(641,p 0x35ad2239ce2c91c318818c2),(256,p 0x739c2108)] ?_
  decide +kernel

theorem step51520 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step28268 : Forces 17 181 12 [1,3,0,0,0,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51514⟩, step51515⟩, step51516⟩, True.intro⟩, step51517⟩, step51518⟩, True.intro⟩, True.intro⟩, step51519⟩, True.intro⟩, step51520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28269 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(222,p 0x8506b0835641aa32cae51cc4d134618830c2),(222,p 0x8506b0835641aa32cae51cc45134618830c2),(223,p 0x8506b0835635aa32cae51cc44f34618830c2),(666,p 0x2689e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step28270 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
