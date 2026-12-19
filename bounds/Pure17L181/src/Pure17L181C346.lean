import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20101 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20102 : Forces 17 181 12 [1,3,11,0,0,6,0,0,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step39229 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629265728e626394834618830c2),(4,p 0x8506b10b662925d728e622394834618830c2),(12,p 0x8506b0eb662925d524e622394834518828c2),(8,p 0x84d6b0cb25a9255320e61e294824418820c2),(4,p 0x35ad32b94a491447398314a1c318818c2),(2,p 0x35ad2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step39230 : Forces 17 181 13 [1,3,12,11,0,6,0,0,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39231 : Forces 17 181 13 [1,3,0,11,12,6,0,0,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x428358861354932b96730a39441c83c718838c2),(14006,p 0x42835885b314932b94730939439c834618830c2),(16807,p 0x42835885b314932a94730839439c834618830c2),(8403,p 0x42835885b31492ea94730839439c834618830c2),(11205,p 0x4283587db31492ea94730839439c834618830c2),(2801,p 0x213dac32c96a4954c939839ca24418820c2),(1400,p 0x2139ac32c96a4954c839839ca24418820c2),(30813,p 0x2135ac32c96a4954c839839ca24418820c2),(4201,p 0xf9ad6195ca5249a241cc24318818c2),(4202,p 0x1ad69754a52489e39cc1c318818c2),(9804,p 0x6b5a5ca52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step78216 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,0,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78217 : Forces 17 181 15 [1,3,14,11,0,6,12,0,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78218 : Forces 17 181 15 [1,3,0,11,14,6,12,0,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac4309aa4992d0716830a41442083c718838c2),(14006,p 0x10a0d6216cc524c96838a4184a0a34618830c2),(16807,p 0x10a0d6216cc524c94838a418420a34618830c2),(8403,p 0x10a0d6216cc524b94838a418420a34618830c2),(11205,p 0x10a0d61f6cc524b94838a418420a34618830c2),(2801,p 0x84f6b0cb25a9254941c4a0c24418820c2),(1400,p 0x84e6b0cb25a9254941c420c24418820c2),(30813,p 0x84d6b0cb25a9254941c420c24418820c2),(4201,p 0x7cd6b0cae52924c841c420c24318818c2),(4202,p 0x1ad69754a52442101c318818c2),(9804,p 0x6b5a5ca52842101c318818c2)] ?_
  decide +kernel

theorem step78219 : Forces 17 181 15 [1,3,0,11,0,6,12,14,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2141ac42d98a48c5205a8e29462641483c618830c2),(967,p 0x84e6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step78220 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,14,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(465,p 0x2141ac3a62d431692e520e290622394834618830c2),(233,p 0x2141ac3662d431692a4a0e25061e39482c418820c2),(465,p 0x213dac3262d42d692a4a0e25061e314824418820c2),(1860,p 0x5ad6)] ?_
  decide +kernel

theorem step123070 : Forces 17 181 17 [1,3,0,11,0,6,12,0,9,0,14,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123071 : Forces 17 181 17 [1,3,16,11,0,6,12,0,9,0,14,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a495250712830f1ca40c51852882942),(3,p 0xa5284210)] ?_
  decide +kernel

theorem step123072 : Forces 17 181 17 [1,3,0,11,16,6,12,0,9,0,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step123073 : Forces 17 181 17 [1,3,0,11,0,6,12,16,9,0,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(967,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step151867 : Forces 17 181 18 [1,3,0,11,0,6,12,0,9,16,14,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151868 : Forces 17 181 18 [1,3,17,11,0,6,12,0,9,16,14,10,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42835841ab1ad51729071483111ca40c51862883142),(1539,p 0x4210)] ?_
  decide +kernel

theorem step151869 : Forces 17 181 18 [1,3,0,11,17,6,12,0,9,16,14,10,0,8,5,2] [] Required := by
  refine priced 10005 [(460,p 0x8506b0835639aa1ad4992d0716830941442083c718838c2),(345,p 0x8506b06b5654941c4a0c24418820c2),(229,p 0x842018c6)] ?_
  decide +kernel

theorem step151870 : Forces 17 181 18 [1,3,0,11,0,6,12,17,9,16,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x8506b0835635aa2641483c618830c2),(967,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step151871 : Forces 17 181 18 [1,3,0,11,0,6,12,0,9,16,14,10,17,8,5,2] [] Required := by
  refine collision 9 11 12 15 30 ?_
  decide +kernel

theorem step123074 : Forces 17 181 17 [1,3,0,11,0,6,12,0,9,16,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step151867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151868⟩, True.intro⟩, step151869⟩, True.intro⟩, True.intro⟩, step151870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123075 : Forces 17 181 17 [1,3,0,11,0,6,12,0,9,0,14,10,16,8,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step97944 : Forces 17 181 16 [1,3,0,11,0,6,12,0,9,0,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123071⟩, True.intro⟩, step123072⟩, True.intro⟩, True.intro⟩, step123073⟩, True.intro⟩, step123074⟩, True.intro⟩, True.intro⟩, step123075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78221 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,0,14,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97944
  decide +kernel

theorem step78222 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,0,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61771 : Forces 17 181 14 [1,3,0,11,0,6,12,0,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78217⟩, True.intro⟩, step78218⟩, True.intro⟩, True.intro⟩, step78219⟩, True.intro⟩, step78220⟩, step78221⟩, True.intro⟩, step78222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39232 : Forces 17 181 13 [1,3,0,11,0,6,12,0,9,0,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61771
  decide +kernel

theorem step39233 : Forces 17 181 13 [1,3,0,11,0,6,0,12,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(296,p 0x42835885b314918a41728e626414834618830c2),(237,p 0x428358859314918a41528e622394834618830c2),(29,p 0x428358759314916a41528e622394834618830c2),(89,p 0x4273586592d4914a41324e61e314824418820c2),(414,p 0x4273586592d4914a41320e61a314824418820c2),(237,p 0xb94a50739c18c6)] ?_
  decide +kernel

theorem step78223 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,12,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78224 : Forces 17 181 15 [1,3,14,11,0,6,0,0,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78225 : Forces 17 181 15 [1,3,0,11,14,6,0,0,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2141ac426ad4316932b94730939439c834618830c2),(521,p 0x2141ac426ad431692eb94730839439c834618830c2),(208,p 0x2141ac3662d431692ea94730839439c834618830c2),(104,p 0x39ce)] ?_
  decide +kernel

theorem step123076 : Forces 17 181 17 [1,3,0,11,0,6,14,0,9,12,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123077 : Forces 17 181 17 [1,3,16,11,0,6,14,0,9,12,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step123078 : Forces 17 181 17 [1,3,0,11,16,6,14,0,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123079 : Forces 17 181 17 [1,3,0,11,0,6,14,16,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x8506b109ab50c5a462d02d6726394834618830c2),(111,p 0x4283586cc5a862d22d6822394834618830c2),(778,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151872 : Forces 17 181 18 [1,3,0,11,0,6,14,0,9,12,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151873 : Forces 17 181 18 [1,3,17,11,0,6,14,0,9,12,16,10,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 28 ?_
  decide +kernel

theorem step151874 : Forces 17 181 18 [1,3,0,11,17,6,14,0,9,12,16,10,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 28 ?_
  decide +kernel

theorem step151875 : Forces 17 181 18 [1,3,0,11,0,6,14,17,9,12,16,10,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step151876 : Forces 17 181 18 [1,3,0,11,0,6,14,0,9,12,16,10,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step123080 : Forces 17 181 17 [1,3,0,11,0,6,14,0,9,12,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step151872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151873⟩, True.intro⟩, step151874⟩, True.intro⟩, True.intro⟩, step151875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123081 : Forces 17 181 17 [1,3,0,11,0,6,14,0,9,12,0,10,16,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x4282d43569325a0e2d062a41483c718838c2),(14006,p 0x426ad43169325a0e290626394834618830c2),(16807,p 0x426ad4316932520e290622394834618830c2),(8403,p 0x426ad431692e520e290622394834618830c2),(11205,p 0x3e6ad431692e520e290622394834618830c2),(2801,p 0x3262d42d692a4a0e25061e314824418820c2),(1400,p 0x3262d42d692a4a0e21061e314824418820c2),(30813,p 0x3262d42d692a4a0e21061e294824418820c2),(4201,p 0x64b5a89908388418314a24318818c2),(4202,p 0x16b588420314a1c318818c2),(9804,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97945 : Forces 17 181 16 [1,3,0,11,0,6,14,0,9,12,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123077⟩, True.intro⟩, step123078⟩, True.intro⟩, True.intro⟩, step123079⟩, True.intro⟩, True.intro⟩, step123080⟩, True.intro⟩, step123081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78226 : Forces 17 181 15 [1,3,0,11,0,6,14,0,9,12,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97945
  decide +kernel

theorem step78227 : Forces 17 181 15 [1,3,0,11,0,6,0,14,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(323,p 0x2141ac426ad4316918b41728e626394834618830c2),(201,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(81,p 0x2141ac3662d4316916b41528e622394834518828c2),(40,p 0x109cd619316a16b49324e61e314824418820c2),(403,p 0x109cd619316a16b49320e61a314824418820c2),(41,p 0x109ad619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step78228 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,12,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78229 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,12,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61772 : Forces 17 181 14 [1,3,0,11,0,6,0,0,9,12,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78224⟩, True.intro⟩, step78225⟩, True.intro⟩, step78226⟩, step78227⟩, True.intro⟩, True.intro⟩, step78228⟩, True.intro⟩, step78229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39234 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,12,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61772
  decide +kernel

theorem step39235 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,12,10,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42835841ab36629265528e622394834618830c2),(769,p 0x529444739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step39236 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629265728e626394834618830c2),(4,p 0x10b662925d728e622394834618830c2),(12,p 0xeb662925d524e622394834518828c2),(8,p 0xcb25a9255320e61e294824418820c2),(4,p 0x32b94a491447398314a1c318818c2),(2,p 0x2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step20103 : Forces 17 181 12 [1,3,0,11,0,6,0,0,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39230⟩, True.intro⟩, step39231⟩, True.intro⟩, step39232⟩, step39233⟩, True.intro⟩, step39234⟩, step39235⟩, True.intro⟩, step39236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20104 : Forces 17 181 12 [1,3,0,0,11,6,0,0,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(303,p 0x8506b10b6629265728e612728f34618830c2),(455,p 0x8506b10b662925d528e612728f34618830c2),(151,p 0x6b5a5d529492278e73091c318818c2),(152,p 0x1754a52489e39cc1c318818c2)] ?_
  decide +kernel

theorem step39237 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,0,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step39238 : Forces 17 181 13 [1,3,12,0,0,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78230 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,0,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78231 : Forces 17 181 15 [1,3,14,12,0,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78232 : Forces 17 181 15 [1,3,0,12,14,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(133,p 0x2141ac42d98a4992d0714830941442083c718838c2),(134,p 0x10a0d6216cc524b96838a4184a0a34618830c2),(400,p 0x10a0d6216cc524b96838a418420a34618830c2),(133,p 0x10a0d61d64c524b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step78233 : Forces 17 181 15 [1,3,0,12,0,6,11,14,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2141ac42d98a48c5205a8e29462641483c618830c2),(967,p 0x84e6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step78234 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,14,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(465,p 0x2141ac3a62d431692e520e290622394834618830c2),(233,p 0x2141ac3662d431692a4a0e25061e39482c418820c2),(465,p 0x213dac3262d42d692a4a0e25061e314824418820c2),(1860,p 0x5ad6)] ?_
  decide +kernel

theorem step123082 : Forces 17 181 17 [1,3,0,12,0,6,11,0,9,0,14,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123083 : Forces 17 181 17 [1,3,16,12,0,6,11,0,9,0,14,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a495250712830f1ca40c51852882942),(3,p 0xa5284210)] ?_
  decide +kernel

theorem step123084 : Forces 17 181 17 [1,3,0,12,16,6,11,0,9,0,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step123085 : Forces 17 181 17 [1,3,0,12,0,6,11,16,9,0,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(967,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step170874 : Forces 17 181 19 [1,3,0,12,0,6,11,0,9,16,14,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170875 : Forces 17 181 19 [1,3,18,12,0,6,11,0,9,16,14,10,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 30 ?_
  decide +kernel

theorem step170876 : Forces 17 181 19 [1,3,0,12,18,6,11,0,9,16,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step170877 : Forces 17 181 19 [1,3,0,12,0,6,11,18,9,16,14,10,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac735435a92641483c718838c2),(3,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step170878 : Forces 17 181 19 [1,3,0,12,0,6,11,0,9,16,14,10,18,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step151877 : Forces 17 181 18 [1,3,0,12,0,6,11,0,9,16,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step170874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170875⟩, True.intro⟩, step170876⟩, True.intro⟩, True.intro⟩, step170877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123086 : Forces 17 181 17 [1,3,0,12,0,6,11,0,9,16,14,10,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step151877
  decide +kernel

theorem step123087 : Forces 17 181 17 [1,3,0,12,0,6,11,0,9,0,14,10,16,8,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step97946 : Forces 17 181 16 [1,3,0,12,0,6,11,0,9,0,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123083⟩, True.intro⟩, step123084⟩, True.intro⟩, True.intro⟩, step123085⟩, True.intro⟩, step123086⟩, True.intro⟩, True.intro⟩, step123087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78235 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,0,14,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97946
  decide +kernel

theorem step78236 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,0,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61773 : Forces 17 181 14 [1,3,0,12,0,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78231⟩, True.intro⟩, step78232⟩, True.intro⟩, True.intro⟩, step78233⟩, True.intro⟩, step78234⟩, step78235⟩, True.intro⟩, step78236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39239 : Forces 17 181 13 [1,3,0,12,0,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61773
  decide +kernel

theorem step39240 : Forces 17 181 13 [1,3,0,0,12,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(159,p 0x4283588614149325a0e2d061482913c718838c2),(79,p 0x42835885b3149325a0e290614829134618830c2),(318,p 0x42835885b31492e520e290614829134618830c2),(79,p 0x42835885b31492e520e290612828f34618830c2),(635,p 0x1ad697294a1084091c318818c2)] ?_
  decide +kernel

theorem step39241 : Forces 17 181 13 [1,3,0,0,0,6,11,12,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835885b314918a40b51c528c4cf34618830c2),(111,p 0x2141ac32c96a48a520528e44d24418820c2),(222,p 0x109ad61964b52452903cb24418820c2),(111,p 0x109ad6195ca52452903cb24418820c2),(222,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step78237 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,12,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78238 : Forces 17 181 15 [1,3,14,0,0,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step123088 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,12,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123089 : Forces 17 181 17 [1,3,16,14,0,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step123090 : Forces 17 181 17 [1,3,0,14,16,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123091 : Forces 17 181 17 [1,3,0,14,0,6,11,16,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x8506b109ab50c5a462d02d6726394834618830c2),(111,p 0x4283586cc5a862d22d6822394834618830c2),(778,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step170879 : Forces 17 181 19 [1,3,0,14,0,6,11,0,9,12,16,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170880 : Forces 17 181 19 [1,3,18,14,0,6,11,0,9,12,16,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170881 : Forces 17 181 19 [1,3,0,14,18,6,11,0,9,12,16,10,0,8,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step170882 : Forces 17 181 19 [1,3,0,14,0,6,11,18,9,12,16,10,0,8,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step170883 : Forces 17 181 19 [1,3,0,14,0,6,11,0,9,12,16,10,18,8,5,2] [] Required := by
  refine collision 10 12 12 14 26 ?_
  decide +kernel

theorem step151878 : Forces 17 181 18 [1,3,0,14,0,6,11,0,9,12,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step170879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170880⟩, True.intro⟩, step170881⟩, True.intro⟩, True.intro⟩, step170882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123092 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,12,16,10,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step151878
  decide +kernel

theorem step123093 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,12,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97947 : Forces 17 181 16 [1,3,0,14,0,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123089⟩, True.intro⟩, step123090⟩, True.intro⟩, True.intro⟩, step123091⟩, True.intro⟩, True.intro⟩, step123092⟩, True.intro⟩, step123093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78239 : Forces 17 181 15 [1,3,0,14,0,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97947
  decide +kernel

theorem step78240 : Forces 17 181 15 [1,3,0,0,14,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(379,p 0x2141ac4282d43569325a0e2d061482933c718838c2),(151,p 0x2141ac3e6ad431692e520e290612828f34618830c2),(76,p 0x2141ac3662d42d692a520e250610828f24418820c2),(379,p 0x735a2d6b1084091c318818c2),(303,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step78241 : Forces 17 181 15 [1,3,0,0,0,6,11,14,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(339,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(339,p 0x8506b0e9ab50c5a45ad044f34518828c2),(339,p 0x426b5864c5a85ad23cb24418820c2),(169,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step78242 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,12,14,10,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78243 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,12,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61774 : Forces 17 181 14 [1,3,0,0,0,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78238⟩, step78239⟩, step78240⟩, True.intro⟩, True.intro⟩, step78241⟩, True.intro⟩, True.intro⟩, step78242⟩, True.intro⟩, step78243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39242 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,12,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61774
  decide +kernel

theorem step78244 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,0,12,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step78245 : Forces 17 181 15 [1,3,14,0,0,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step123094 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,0,12,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123095 : Forces 17 181 17 [1,3,16,14,0,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step123096 : Forces 17 181 17 [1,3,0,14,16,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step123097 : Forces 17 181 17 [1,3,0,14,0,6,11,16,9,0,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(967,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step170884 : Forces 17 181 19 [1,3,0,14,0,6,11,0,9,16,12,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170885 : Forces 17 181 19 [1,3,18,14,0,6,11,0,9,16,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step170886 : Forces 17 181 19 [1,3,0,14,18,6,11,0,9,16,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step170887 : Forces 17 181 19 [1,3,0,14,0,6,11,18,9,16,12,10,0,8,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step170888 : Forces 17 181 19 [1,3,0,14,0,6,11,0,9,16,12,10,18,8,5,2] [] Required := by
  refine collision 9 11 11 13 28 ?_
  decide +kernel

theorem step151879 : Forces 17 181 18 [1,3,0,14,0,6,11,0,9,16,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step170884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170885⟩, True.intro⟩, step170886⟩, True.intro⟩, True.intro⟩, step170887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123098 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,16,12,10,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step151879
  decide +kernel

theorem step123099 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,0,12,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97948 : Forces 17 181 16 [1,3,0,14,0,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123095⟩, True.intro⟩, step123096⟩, True.intro⟩, True.intro⟩, step123097⟩, True.intro⟩, step123098⟩, True.intro⟩, True.intro⟩, step123099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78246 : Forces 17 181 15 [1,3,0,14,0,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97948
  decide +kernel

theorem step78247 : Forces 17 181 15 [1,3,0,0,14,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(371,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(370,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step78248 : Forces 17 181 15 [1,3,0,0,0,6,11,14,9,0,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(596,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(54,p 0x8506b07b5664b52452903cd24418820c2),(271,p 0x426b5864b52452903cb24418820c2),(299,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step78249 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,14,12,10,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78250 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,0,12,10,14,8,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step61775 : Forces 17 181 14 [1,3,0,0,0,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78245⟩, step78246⟩, step78247⟩, True.intro⟩, True.intro⟩, step78248⟩, True.intro⟩, step78249⟩, True.intro⟩, True.intro⟩, step78250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39243 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,0,12,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61775
  decide +kernel

theorem step39244 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,0,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step20105 : Forces 17 181 12 [1,3,0,0,0,6,11,0,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39238⟩, step39239⟩, step39240⟩, True.intro⟩, True.intro⟩, step39241⟩, True.intro⟩, step39242⟩, step39243⟩, True.intro⟩, step39244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20106 : Forces 17 181 12 [1,3,0,0,0,6,0,11,9,0,0,10,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b10b6629231482e51cc4cf34618830c2),(1,p 0x8506b10b6629231482a51cc44f34618830c2),(1,p 0x84e6b0cb25a9229482649cc3cd24418820c2),(1,p 0x6b5a5d529491e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39245 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,11,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39246 : Forces 17 181 13 [1,3,12,0,0,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78251 : Forces 17 181 15 [1,3,0,12,0,6,0,0,9,11,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78252 : Forces 17 181 15 [1,3,14,12,0,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78253 : Forces 17 181 15 [1,3,0,12,14,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78254 : Forces 17 181 15 [1,3,0,12,0,6,14,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step78255 : Forces 17 181 15 [1,3,0,12,0,6,0,14,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(323,p 0x2141ac426ad4316918b41728e626394834618830c2),(201,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(81,p 0x2141ac3662d4316916b41528e622394834518828c2),(40,p 0x109cd619316a16b49324e61e314824418820c2),(403,p 0x109cd619316a16b49320e61a314824418820c2),(41,p 0x109ad619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step78256 : Forces 17 181 15 [1,3,0,12,0,6,0,0,9,11,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78257 : Forces 17 181 15 [1,3,0,12,0,6,0,0,9,11,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61776 : Forces 17 181 14 [1,3,0,12,0,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78252⟩, True.intro⟩, step78253⟩, True.intro⟩, step78254⟩, step78255⟩, True.intro⟩, True.intro⟩, step78256⟩, True.intro⟩, step78257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39247 : Forces 17 181 13 [1,3,0,12,0,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61776
  decide +kernel

theorem step39248 : Forces 17 181 13 [1,3,0,0,12,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step78258 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,11,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78259 : Forces 17 181 15 [1,3,14,0,0,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step123100 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,11,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123101 : Forces 17 181 17 [1,3,16,14,0,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step123102 : Forces 17 181 17 [1,3,0,14,16,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123103 : Forces 17 181 17 [1,3,0,14,0,6,12,16,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x8506b109ab50c5a462d02d6726394834618830c2),(111,p 0x4283586cc5a862d22d6822394834618830c2),(778,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151880 : Forces 17 181 18 [1,3,0,14,0,6,12,0,9,11,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151881 : Forces 17 181 18 [1,3,17,14,0,6,12,0,9,11,16,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step151882 : Forces 17 181 18 [1,3,0,14,17,6,12,0,9,11,16,10,0,8,5,2] [] Required := by
  refine collision 3 6 9 12 37 ?_
  decide +kernel

theorem step151883 : Forces 17 181 18 [1,3,0,14,0,6,12,17,9,11,16,10,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step151884 : Forces 17 181 18 [1,3,0,14,0,6,12,0,9,11,16,10,17,8,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step123104 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,11,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step151880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151881⟩, True.intro⟩, step151882⟩, True.intro⟩, True.intro⟩, step151883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123105 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,11,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97949 : Forces 17 181 16 [1,3,0,14,0,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step123100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123101⟩, True.intro⟩, step123102⟩, True.intro⟩, True.intro⟩, step123103⟩, True.intro⟩, True.intro⟩, step123104⟩, True.intro⟩, step123105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78260 : Forces 17 181 15 [1,3,0,14,0,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97949
  decide +kernel

theorem step78261 : Forces 17 181 15 [1,3,0,0,14,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78262 : Forces 17 181 15 [1,3,0,0,0,6,12,14,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78263 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,11,14,10,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78264 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,11,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61777 : Forces 17 181 14 [1,3,0,0,0,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step78258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78259⟩, step78260⟩, step78261⟩, True.intro⟩, True.intro⟩, step78262⟩, True.intro⟩, True.intro⟩, step78263⟩, True.intro⟩, step78264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39249 : Forces 17 181 13 [1,3,0,0,0,6,12,0,9,11,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61777
  decide +kernel

theorem step39250 : Forces 17 181 13 [1,3,0,0,0,6,0,12,9,11,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835884d5a862d231682a51cc4cf34618830c2),(256,p 0x2139ac3262d42d692649cc3cd24418820c2),(257,p 0x2139ac3262d42d692641cc34d24418820c2),(256,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step39251 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,11,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39252 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,11,0,10,12,8,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20107 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step39245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39246⟩, step39247⟩, step39248⟩, True.intro⟩, step39249⟩, step39250⟩, True.intro⟩, True.intro⟩, step39251⟩, True.intro⟩, step39252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20108 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,11,10,0,8,5,2] [] Required := by
  refine priced 10002 [(40,p 0x8506b0835684e524cb259cc4d13c718838c2),(241,p 0x8506b083566cc524cae51cc4cf34618830c2),(80,p 0x8506b083566cc524cae51cc44f34618830c2),(282,p 0x8506b083566cc524caa51cc44f34618830c2),(160,p 0x8506b06b5664c524aa649cc3cd24418820c2),(402,p 0xa52889e39cc2c91c318818c2),(120,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step20109 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8331 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20102⟩, step20103⟩, step20104⟩, True.intro⟩, step20105⟩, step20106⟩, True.intro⟩, step20107⟩, step20108⟩, True.intro⟩, step20109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8332 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,0,0,0,10,8,5,2] [] Required := by
  refine priced 5001 [(18,p 0x86174d524cae51cc4cf34618830c2),(18,p 0x8616cc524cae51cc4cf34618830c2),(254,p 0x8616cc524bae51cc44f34618830c2),(18,p 0x8616cc524baa51cc3cd24418820c2),(163,p 0x7595cb524aa641cc3cd24418820c2),(145,p 0x6575ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8333 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32cae51cc4cf34618830c2),(4,p 0x21861356a32bae51cc44f34618830c2),(12,p 0x2185d356a32baa49cc44f34518828c2),(8,p 0x216d9316a2eaa641cc3cb24418820c2),(4,p 0x1b6592d6a2a8a239cc3491c318818c2),(2,p 0x1b64b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8334 : Forces 17 181 11 [1,3,10,0,0,6,0,0,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

end Pure17L181
