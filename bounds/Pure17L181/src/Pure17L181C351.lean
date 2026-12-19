import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20200 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20201 : Forces 17 181 12 [1,3,11,0,0,6,0,0,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step39373 : Forces 17 181 13 [1,3,0,11,0,6,0,0,10,0,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629265728e626394834618830c2),(4,p 0x8506b10b662925d728e622394834618830c2),(12,p 0x8506b0eb662925d524e622394834518828c2),(8,p 0x84d6b0cb25a9255320e61e294824418820c2),(4,p 0x35ad32b94a491447398314a1c318818c2),(2,p 0x35ad2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step39374 : Forces 17 181 13 [1,3,12,11,0,6,0,0,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39375 : Forces 17 181 13 [1,3,0,11,12,6,0,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x428358861354932b96730a39441c83c718838c2),(14006,p 0x42835885b314932b94730939439c834618830c2),(16807,p 0x42835885b314932a94730839439c834618830c2),(8403,p 0x42835885b31492ea94730839439c834618830c2),(11205,p 0x4283587db31492ea94730839439c834618830c2),(2801,p 0x213dac32c96a4954c939839ca24418820c2),(1400,p 0x2139ac32c96a4954c839839ca24418820c2),(30813,p 0x2135ac32c96a4954c839839ca24418820c2),(4201,p 0xf9ad6195ca5249a241cc24318818c2),(4202,p 0x1ad69754a52489e39cc1c318818c2),(9804,p 0x6b5a5ca52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step78391 : Forces 17 181 15 [1,3,0,11,0,6,12,0,10,0,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78392 : Forces 17 181 15 [1,3,14,11,0,6,12,0,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78393 : Forces 17 181 15 [1,3,0,11,14,6,12,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(133,p 0x2141ac42d98a4992d0714830941442083c718838c2),(134,p 0x10a0d6216cc524b96838a4184a0a34618830c2),(400,p 0x10a0d6216cc524b96838a418420a34618830c2),(133,p 0x10a0d61d64c524b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step78394 : Forces 17 181 15 [1,3,0,11,0,6,12,14,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2141ac42d98a48c5205a8e29462641483c618830c2),(967,p 0x84e6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step123150 : Forces 17 181 17 [1,3,0,11,0,6,12,0,10,14,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123151 : Forces 17 181 17 [1,3,16,11,0,6,12,0,10,14,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(857,p 0x10a0d61b316a18b495250712830f1ca40c51852882942),(286,p 0x2141ac3262d42d692a4a0e21061e3148),(2286,p 0xb5ac4210)] ?_
  decide +kernel

theorem step123152 : Forces 17 181 17 [1,3,0,11,16,6,12,0,10,14,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123153 : Forces 17 181 17 [1,3,0,11,0,6,12,16,10,14,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(152,p 0x8506b109cb50c5a462d02d6726414834618830c2),(303,p 0x42835874d5a862d2316822394834618830c2),(757,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151918 : Forces 17 181 18 [1,3,0,11,0,6,12,0,10,14,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151919 : Forces 17 181 18 [1,3,17,11,0,6,12,0,10,14,16,9,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42835841ab1ad51729071483111ca40c51862883142),(1539,p 0x4210)] ?_
  decide +kernel

theorem step151920 : Forces 17 181 18 [1,3,0,11,17,6,12,0,10,14,16,9,0,8,5,2] [] Required := by
  refine priced 10003 [(185,p 0x8506b0835639aa1ad4992d0716830a4144a083c718838c2),(556,p 0x2141ac20d58d6a8b94838a4184a0a3c618830c2)] ?_
  decide +kernel

theorem step151921 : Forces 17 181 18 [1,3,0,11,0,6,12,17,10,14,16,9,0,8,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step151922 : Forces 17 181 18 [1,3,0,11,0,6,12,0,10,14,16,9,17,8,5,2] [] Required := by
  refine collision 9 11 12 15 30 ?_
  decide +kernel

theorem step123154 : Forces 17 181 17 [1,3,0,11,0,6,12,0,10,14,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151919⟩, True.intro⟩, step151920⟩, True.intro⟩, True.intro⟩, step151921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123155 : Forces 17 181 17 [1,3,0,11,0,6,12,0,10,14,0,9,16,8,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step97959 : Forces 17 181 16 [1,3,0,11,0,6,12,0,10,14,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123151⟩, True.intro⟩, step123152⟩, True.intro⟩, True.intro⟩, step123153⟩, True.intro⟩, True.intro⟩, step123154⟩, True.intro⟩, step123155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78395 : Forces 17 181 15 [1,3,0,11,0,6,12,0,10,14,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97959
  decide +kernel

theorem step78396 : Forces 17 181 15 [1,3,0,11,0,6,12,0,10,0,14,9,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314932520e290622394834618830c2),(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step78397 : Forces 17 181 15 [1,3,0,11,0,6,12,0,10,0,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61796 : Forces 17 181 14 [1,3,0,11,0,6,12,0,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78392⟩, True.intro⟩, step78393⟩, True.intro⟩, True.intro⟩, step78394⟩, True.intro⟩, step78395⟩, step78396⟩, True.intro⟩, step78397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39376 : Forces 17 181 13 [1,3,0,11,0,6,12,0,10,0,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61796
  decide +kernel

theorem step39377 : Forces 17 181 13 [1,3,0,11,0,6,0,12,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(296,p 0x42835885b314918a41728e626414834618830c2),(237,p 0x428358859314918a41528e622394834618830c2),(29,p 0x428358759314916a41528e622394834618830c2),(89,p 0x4273586592d4914a41324e61e314824418820c2),(414,p 0x4273586592d4914a41320e61a314824418820c2),(237,p 0xb94a50739c18c6)] ?_
  decide +kernel

theorem step78398 : Forces 17 181 15 [1,3,0,11,0,6,0,0,10,12,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78399 : Forces 17 181 15 [1,3,14,11,0,6,0,0,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78400 : Forces 17 181 15 [1,3,0,11,14,6,0,0,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2141ac426ad4316932b94730939439c834618830c2),(521,p 0x2141ac426ad431692eb94730839439c834618830c2),(208,p 0x2141ac3662d431692ea94730839439c834618830c2),(104,p 0x39ce)] ?_
  decide +kernel

theorem step123156 : Forces 17 181 17 [1,3,0,11,0,6,14,0,10,12,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123157 : Forces 17 181 17 [1,3,16,11,0,6,14,0,10,12,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step123158 : Forces 17 181 17 [1,3,0,11,16,6,14,0,10,12,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step123159 : Forces 17 181 17 [1,3,0,11,0,6,14,16,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835884d5a862d2316822394834618830c2),(186,p 0x42835874c5a862d22d6822394834618830c2),(555,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151923 : Forces 17 181 18 [1,3,0,11,0,6,14,0,10,12,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151924 : Forces 17 181 18 [1,3,17,11,0,6,14,0,10,12,16,9,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 28 ?_
  decide +kernel

theorem step151925 : Forces 17 181 18 [1,3,0,11,17,6,14,0,10,12,16,9,0,8,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step151926 : Forces 17 181 18 [1,3,0,11,0,6,14,17,10,12,16,9,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step151927 : Forces 17 181 18 [1,3,0,11,0,6,14,0,10,12,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step123160 : Forces 17 181 17 [1,3,0,11,0,6,14,0,10,12,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151924⟩, True.intro⟩, step151925⟩, True.intro⟩, True.intro⟩, step151926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123161 : Forces 17 181 17 [1,3,0,11,0,6,14,0,10,12,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97960 : Forces 17 181 16 [1,3,0,11,0,6,14,0,10,12,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123157⟩, True.intro⟩, step123158⟩, True.intro⟩, True.intro⟩, step123159⟩, True.intro⟩, True.intro⟩, step123160⟩, True.intro⟩, step123161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78401 : Forces 17 181 15 [1,3,0,11,0,6,14,0,10,12,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97960
  decide +kernel

theorem step78402 : Forces 17 181 15 [1,3,0,11,0,6,0,14,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a16b49320e61e314824418820c2),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78403 : Forces 17 181 15 [1,3,0,11,0,6,0,0,10,12,14,9,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78404 : Forces 17 181 15 [1,3,0,11,0,6,0,0,10,12,0,9,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step61797 : Forces 17 181 14 [1,3,0,11,0,6,0,0,10,12,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78399⟩, True.intro⟩, step78400⟩, True.intro⟩, step78401⟩, step78402⟩, True.intro⟩, True.intro⟩, step78403⟩, True.intro⟩, step78404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39378 : Forces 17 181 13 [1,3,0,11,0,6,0,0,10,12,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61797
  decide +kernel

theorem step39379 : Forces 17 181 13 [1,3,0,11,0,6,0,0,10,0,12,9,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42835841ab36629265528e622394834618830c2),(769,p 0x529444739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step39380 : Forces 17 181 13 [1,3,0,11,0,6,0,0,10,0,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629265728e626394834618830c2),(4,p 0x10b662925d728e622394834618830c2),(12,p 0xeb662925d524e622394834518828c2),(8,p 0xcb25a9255320e61e294824418820c2),(4,p 0x32b94a491447398314a1c318818c2),(2,p 0x2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step20202 : Forces 17 181 12 [1,3,0,11,0,6,0,0,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step39373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39374⟩, True.intro⟩, step39375⟩, True.intro⟩, step39376⟩, step39377⟩, True.intro⟩, step39378⟩, step39379⟩, True.intro⟩, step39380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20203 : Forces 17 181 12 [1,3,0,0,11,6,0,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(303,p 0x8506b10b6629265728e612728f34618830c2),(455,p 0x8506b10b662925d528e612728f34618830c2),(151,p 0x6b5a5d529492278e73091c318818c2),(152,p 0x1754a52489e39cc1c318818c2)] ?_
  decide +kernel

theorem step39381 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,0,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step39382 : Forces 17 181 13 [1,3,12,0,0,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78405 : Forces 17 181 15 [1,3,0,12,0,6,11,0,10,0,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78406 : Forces 17 181 15 [1,3,14,12,0,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78407 : Forces 17 181 15 [1,3,0,12,14,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(133,p 0x2141ac42d98a4992d0714830941442083c718838c2),(134,p 0x10a0d6216cc524b96838a4184a0a34618830c2),(400,p 0x10a0d6216cc524b96838a418420a34618830c2),(133,p 0x10a0d61d64c524b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step78408 : Forces 17 181 15 [1,3,0,12,0,6,11,14,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2141ac42d98a48c5205a8e29462641483c618830c2),(967,p 0x84e6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step123162 : Forces 17 181 17 [1,3,0,12,0,6,11,0,10,14,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123163 : Forces 17 181 17 [1,3,16,12,0,6,11,0,10,14,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(857,p 0x10a0d61b316a18b495250712830f1ca40c51852882942),(286,p 0x2141ac3262d42d692a4a0e21061e3148),(2286,p 0xb5ac4210)] ?_
  decide +kernel

theorem step123164 : Forces 17 181 17 [1,3,0,12,16,6,11,0,10,14,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123165 : Forces 17 181 17 [1,3,0,12,0,6,11,16,10,14,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835884d5a862d2316822394834618830c2),(186,p 0x42835874c5a862d22d6822394834618830c2),(555,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step170905 : Forces 17 181 19 [1,3,0,12,0,6,11,0,10,14,16,9,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170906 : Forces 17 181 19 [1,3,18,12,0,6,11,0,10,14,16,9,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 30 ?_
  decide +kernel

theorem step170907 : Forces 17 181 19 [1,3,0,12,18,6,11,0,10,14,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 30 ?_
  decide +kernel

theorem step170908 : Forces 17 181 19 [1,3,0,12,0,6,11,18,10,14,16,9,0,8,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step170909 : Forces 17 181 19 [1,3,0,12,0,6,11,0,10,14,16,9,18,8,5,2] [] Required := by
  refine collision 8 11 11 15 40 ?_
  decide +kernel

theorem step151928 : Forces 17 181 18 [1,3,0,12,0,6,11,0,10,14,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step170905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170906⟩, True.intro⟩, step170907⟩, True.intro⟩, True.intro⟩, step170908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123166 : Forces 17 181 17 [1,3,0,12,0,6,11,0,10,14,16,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step151928
  decide +kernel

theorem step123167 : Forces 17 181 17 [1,3,0,12,0,6,11,0,10,14,0,9,16,8,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step97961 : Forces 17 181 16 [1,3,0,12,0,6,11,0,10,14,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123163⟩, True.intro⟩, step123164⟩, True.intro⟩, True.intro⟩, step123165⟩, True.intro⟩, True.intro⟩, step123166⟩, True.intro⟩, step123167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78409 : Forces 17 181 15 [1,3,0,12,0,6,11,0,10,14,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97961
  decide +kernel

theorem step78410 : Forces 17 181 15 [1,3,0,12,0,6,11,0,10,0,14,9,0,8,5,2] [] Required := by
  refine priced 10004 [(317,p 0x2141ac20d59d3549325a0e29062641483c718838c2),(239,p 0x2141ac20d59b31492e520e290622394834618830c2),(238,p 0x2141ac1ad59931492a4a0e25061e314824418820c2),(952,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step78411 : Forces 17 181 15 [1,3,0,12,0,6,11,0,10,0,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61798 : Forces 17 181 14 [1,3,0,12,0,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78406⟩, True.intro⟩, step78407⟩, True.intro⟩, True.intro⟩, step78408⟩, True.intro⟩, step78409⟩, step78410⟩, True.intro⟩, step78411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39383 : Forces 17 181 13 [1,3,0,12,0,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61798
  decide +kernel

theorem step39384 : Forces 17 181 13 [1,3,0,0,12,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(159,p 0x4283588614149325a0e2d061482913c718838c2),(79,p 0x42835885b3149325a0e290614829134618830c2),(318,p 0x42835885b31492e520e290614829134618830c2),(79,p 0x42835885b31492e520e290612828f34618830c2),(635,p 0x1ad697294a1084091c318818c2)] ?_
  decide +kernel

theorem step39385 : Forces 17 181 13 [1,3,0,0,0,6,11,12,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835885b314918a40b51c528c4cf34618830c2),(111,p 0x2141ac32c96a48a520528e44d24418820c2),(222,p 0x109ad61964b52452903cb24418820c2),(111,p 0x109ad6195ca52452903cb24418820c2),(222,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step78412 : Forces 17 181 15 [1,3,0,0,0,6,11,0,10,12,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78413 : Forces 17 181 15 [1,3,14,0,0,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step123168 : Forces 17 181 17 [1,3,0,14,0,6,11,0,10,12,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123169 : Forces 17 181 17 [1,3,16,14,0,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step123170 : Forces 17 181 17 [1,3,0,14,16,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step123171 : Forces 17 181 17 [1,3,0,14,0,6,11,16,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(196,p 0x10a0d621416a1cb48c5a062ce31662a49483c718838c2),(196,p 0x4283586cc5a862d22d682239482c518828c2),(784,p 0x2139ac3262d42d691e314824418820c2),(197,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step170910 : Forces 17 181 19 [1,3,0,14,0,6,11,0,10,12,16,9,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170911 : Forces 17 181 19 [1,3,18,14,0,6,11,0,10,12,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step170912 : Forces 17 181 19 [1,3,0,14,18,6,11,0,10,12,16,9,0,8,5,2] [] Required := by
  refine collision 3 6 8 11 38 ?_
  decide +kernel

theorem step170913 : Forces 17 181 19 [1,3,0,14,0,6,11,18,10,12,16,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 28 ?_
  decide +kernel

theorem step170914 : Forces 17 181 19 [1,3,0,14,0,6,11,0,10,12,16,9,18,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step151929 : Forces 17 181 18 [1,3,0,14,0,6,11,0,10,12,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step170910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170911⟩, True.intro⟩, step170912⟩, True.intro⟩, True.intro⟩, step170913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123172 : Forces 17 181 17 [1,3,0,14,0,6,11,0,10,12,16,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step151929
  decide +kernel

theorem step123173 : Forces 17 181 17 [1,3,0,14,0,6,11,0,10,12,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97962 : Forces 17 181 16 [1,3,0,14,0,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123169⟩, True.intro⟩, step123170⟩, True.intro⟩, True.intro⟩, step123171⟩, True.intro⟩, True.intro⟩, step123172⟩, True.intro⟩, step123173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78414 : Forces 17 181 15 [1,3,0,14,0,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97962
  decide +kernel

theorem step78415 : Forces 17 181 15 [1,3,0,0,14,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(379,p 0x2141ac4282d43569325a0e2d061482933c718838c2),(151,p 0x2141ac3e6ad431692e520e290612828f34618830c2),(76,p 0x2141ac3662d42d692a520e250610828f24418820c2),(379,p 0x735a2d6b1084091c318818c2),(303,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step78416 : Forces 17 181 15 [1,3,0,0,0,6,11,14,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78417 : Forces 17 181 15 [1,3,0,0,0,6,11,0,10,12,14,9,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78418 : Forces 17 181 15 [1,3,0,0,0,6,11,0,10,12,0,9,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step61799 : Forces 17 181 14 [1,3,0,0,0,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78413⟩, step78414⟩, step78415⟩, True.intro⟩, True.intro⟩, step78416⟩, True.intro⟩, True.intro⟩, step78417⟩, True.intro⟩, step78418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39386 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,12,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61799
  decide +kernel

theorem step39387 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,0,12,9,0,8,5,2] [] Required := by
  refine priced 10003 [(74,p 0x42835841ab426a9264b41c5a0c4d13c718838c2),(370,p 0x42835841ab36629264b41c520c4cf34618830c2),(149,p 0x42835841ab3662925ca41c520c44f34618830c2),(222,p 0x42835835ab32629254941c4a0c3cd24418820c2),(444,p 0xa52842102c91c318818c2),(222,p 0xa5282108)] ?_
  decide +kernel

theorem step39388 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,0,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step20204 : Forces 17 181 12 [1,3,0,0,0,6,11,0,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step39381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39382⟩, step39383⟩, step39384⟩, True.intro⟩, True.intro⟩, step39385⟩, True.intro⟩, step39386⟩, step39387⟩, True.intro⟩, step39388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20205 : Forces 17 181 12 [1,3,0,0,0,6,0,11,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b10b6629231482e51cc4cf34618830c2),(1,p 0x8506b10b6629231482a51cc44f34618830c2),(1,p 0x84e6b0cb25a9229482649cc3cd24418820c2),(1,p 0x6b5a5d529491e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39389 : Forces 17 181 13 [1,3,0,0,0,6,0,0,10,11,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39390 : Forces 17 181 13 [1,3,12,0,0,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78419 : Forces 17 181 15 [1,3,0,12,0,6,0,0,10,11,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78420 : Forces 17 181 15 [1,3,14,12,0,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78421 : Forces 17 181 15 [1,3,0,12,14,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2141ac426ad4316932b94730939439c834618830c2),(521,p 0x2141ac426ad431692eb94730839439c834618830c2),(208,p 0x2141ac3662d431692ea94730839439c834618830c2),(104,p 0x39ce)] ?_
  decide +kernel

theorem step123174 : Forces 17 181 17 [1,3,0,12,0,6,14,0,10,11,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123175 : Forces 17 181 17 [1,3,16,12,0,6,14,0,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step123176 : Forces 17 181 17 [1,3,0,12,16,6,14,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step151930 : Forces 17 181 18 [1,3,0,12,0,6,14,16,10,11,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step151931 : Forces 17 181 18 [1,3,17,12,0,6,14,16,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step151932 : Forces 17 181 18 [1,3,0,12,17,6,14,16,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step151933 : Forces 17 181 18 [1,3,0,12,0,6,14,16,10,11,17,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step151934 : Forces 17 181 18 [1,3,0,12,0,6,14,16,10,11,0,9,17,8,5,2] [] Required := by
  refine collision 6 8 12 15 30 ?_
  decide +kernel

theorem step123177 : Forces 17 181 17 [1,3,0,12,0,6,14,16,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151931⟩, True.intro⟩, step151932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151933⟩, True.intro⟩, step151934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151935 : Forces 17 181 18 [1,3,0,12,0,6,14,0,10,11,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151936 : Forces 17 181 18 [1,3,17,12,0,6,14,0,10,11,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step151937 : Forces 17 181 18 [1,3,0,12,17,6,14,0,10,11,16,9,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step151938 : Forces 17 181 18 [1,3,0,12,0,6,14,17,10,11,16,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step151939 : Forces 17 181 18 [1,3,0,12,0,6,14,0,10,11,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step123178 : Forces 17 181 17 [1,3,0,12,0,6,14,0,10,11,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151936⟩, True.intro⟩, step151937⟩, True.intro⟩, True.intro⟩, step151938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123179 : Forces 17 181 17 [1,3,0,12,0,6,14,0,10,11,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97963 : Forces 17 181 16 [1,3,0,12,0,6,14,0,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123175⟩, True.intro⟩, step123176⟩, True.intro⟩, True.intro⟩, step123177⟩, True.intro⟩, True.intro⟩, step123178⟩, True.intro⟩, step123179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78422 : Forces 17 181 15 [1,3,0,12,0,6,14,0,10,11,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97963
  decide +kernel

theorem step78423 : Forces 17 181 15 [1,3,0,12,0,6,0,14,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a16b49320e61e314824418820c2),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78424 : Forces 17 181 15 [1,3,0,12,0,6,0,0,10,11,14,9,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78425 : Forces 17 181 15 [1,3,0,12,0,6,0,0,10,11,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61800 : Forces 17 181 14 [1,3,0,12,0,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78420⟩, True.intro⟩, step78421⟩, True.intro⟩, step78422⟩, step78423⟩, True.intro⟩, True.intro⟩, step78424⟩, True.intro⟩, step78425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39391 : Forces 17 181 13 [1,3,0,12,0,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61800
  decide +kernel

theorem step39392 : Forces 17 181 13 [1,3,0,0,12,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step78426 : Forces 17 181 15 [1,3,0,0,0,6,12,0,10,11,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78427 : Forces 17 181 15 [1,3,14,0,0,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step123180 : Forces 17 181 17 [1,3,0,14,0,6,12,0,10,11,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123181 : Forces 17 181 17 [1,3,16,14,0,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step123182 : Forces 17 181 17 [1,3,0,14,16,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123183 : Forces 17 181 17 [1,3,0,14,0,6,12,16,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(196,p 0x10a0d621416a1cb48c5a062ce31662a49483c718838c2),(196,p 0x4283586cc5a862d22d682239482c518828c2),(784,p 0x2139ac3262d42d691e314824418820c2),(197,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step151940 : Forces 17 181 18 [1,3,0,14,0,6,12,0,10,11,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151941 : Forces 17 181 18 [1,3,17,14,0,6,12,0,10,11,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step151942 : Forces 17 181 18 [1,3,0,14,17,6,12,0,10,11,16,9,0,8,5,2] [] Required := by
  refine collision 3 6 8 11 37 ?_
  decide +kernel

theorem step151943 : Forces 17 181 18 [1,3,0,14,0,6,12,17,10,11,16,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step151944 : Forces 17 181 18 [1,3,0,14,0,6,12,0,10,11,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step123184 : Forces 17 181 17 [1,3,0,14,0,6,12,0,10,11,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step151940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151941⟩, True.intro⟩, step151942⟩, True.intro⟩, True.intro⟩, step151943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123185 : Forces 17 181 17 [1,3,0,14,0,6,12,0,10,11,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97964 : Forces 17 181 16 [1,3,0,14,0,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step123180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123181⟩, True.intro⟩, step123182⟩, True.intro⟩, True.intro⟩, step123183⟩, True.intro⟩, True.intro⟩, step123184⟩, True.intro⟩, step123185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78428 : Forces 17 181 15 [1,3,0,14,0,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97964
  decide +kernel

theorem step78429 : Forces 17 181 15 [1,3,0,0,14,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(379,p 0x2141ac4282d43569325a0e2d061482933c718838c2),(151,p 0x2141ac3e6ad431692e520e290612828f34618830c2),(76,p 0x2141ac3662d42d692a520e250610828f24418820c2),(379,p 0x735a2d6b1084091c318818c2),(303,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step78430 : Forces 17 181 15 [1,3,0,0,0,6,12,14,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(870,p 0x8506b0c98b50c5a45ad044f2c418820c2),(434,p 0x42735864c5a85ad23cd24418820c2),(435,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step78431 : Forces 17 181 15 [1,3,0,0,0,6,12,0,10,11,14,9,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c620c5513c718838c2),(445,p 0x35ad22420e3491c318818c2),(667,p 0xd6b442102c91c318818c2),(1333,p 0x2108)] ?_
  decide +kernel

theorem step78432 : Forces 17 181 15 [1,3,0,0,0,6,12,0,10,11,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61801 : Forces 17 181 14 [1,3,0,0,0,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step78426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78427⟩, step78428⟩, step78429⟩, True.intro⟩, True.intro⟩, step78430⟩, True.intro⟩, True.intro⟩, step78431⟩, True.intro⟩, step78432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39393 : Forces 17 181 13 [1,3,0,0,0,6,12,0,10,11,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61801
  decide +kernel

theorem step39394 : Forces 17 181 13 [1,3,0,0,0,6,0,12,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(94,p 0x42835884d5a862d231682e51cc4cf34618830c2),(283,p 0x42835884d5a862d231682a51cc4cf34618830c2),(189,p 0x4283587cd5a862d231682a51cc44f34618830c2),(94,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(283,p 0x213dac3262d431692649cc3cd24418820c2),(283,p 0x2d6b1e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39395 : Forces 17 181 13 [1,3,0,0,0,6,0,0,10,11,12,9,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step39396 : Forces 17 181 13 [1,3,0,0,0,6,0,0,10,11,0,9,12,8,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step20206 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step39389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39390⟩, step39391⟩, step39392⟩, True.intro⟩, step39393⟩, step39394⟩, True.intro⟩, True.intro⟩, step39395⟩, True.intro⟩, step39396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20207 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,0,11,9,0,8,5,2] [] Required := by
  refine priced 10002 [(40,p 0x8506b0835684e524cb259cc4d13c718838c2),(241,p 0x8506b083566cc524cae51cc4cf34618830c2),(80,p 0x8506b083566cc524cae51cc44f34618830c2),(282,p 0x8506b083566cc524caa51cc44f34618830c2),(160,p 0x8506b06b5664c524aa649cc3cd24418820c2),(402,p 0xa52889e39cc2c91c318818c2),(120,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step20208 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,0,0,9,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8359 : Forces 17 181 11 [1,3,0,0,0,6,0,0,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20201⟩, step20202⟩, step20203⟩, True.intro⟩, step20204⟩, step20205⟩, True.intro⟩, step20206⟩, step20207⟩, True.intro⟩, step20208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20209 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20210 : Forces 17 181 12 [1,3,11,0,0,6,0,0,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

end Pure17L181
