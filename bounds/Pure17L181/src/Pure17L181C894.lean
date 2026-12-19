import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step51953 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step51954 : Forces 17 181 13 [1,3,12,0,0,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86940 : Forces 17 181 15 [1,3,0,12,0,10,0,0,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step86941 : Forces 17 181 15 [1,3,14,12,0,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step86942 : Forces 17 181 15 [1,3,0,12,14,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932b94730939439c834618830c2),(416,p 0x2141ac3a6ad431692ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step134621 : Forces 17 181 17 [1,3,0,12,0,10,14,0,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134622 : Forces 17 181 17 [1,3,16,12,0,10,14,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step134623 : Forces 17 181 17 [1,3,0,12,16,10,14,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(625,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(208,p 0x8506b0d98b50c5a4b948389418420a34618830c2)] ?_
  decide +kernel

theorem step159404 : Forces 17 181 18 [1,3,0,12,0,10,14,16,11,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159405 : Forces 17 181 18 [1,3,17,12,0,10,14,16,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step159406 : Forces 17 181 18 [1,3,0,12,17,10,14,16,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step172992 : Forces 17 181 19 [1,3,0,12,0,10,14,16,11,9,17,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172993 : Forces 17 181 19 [1,3,18,12,0,10,14,16,11,9,17,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 30 ?_
  decide +kernel

theorem step172994 : Forces 17 181 19 [1,3,0,12,18,10,14,16,11,9,17,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step172995 : Forces 17 181 19 [1,3,0,12,0,10,14,16,11,9,17,6,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step159407 : Forces 17 181 18 [1,3,0,12,0,10,14,16,11,9,17,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172993⟩, True.intro⟩, step172994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159408 : Forces 17 181 18 [1,3,0,12,0,10,14,16,11,9,0,6,17,8,5,2] [] Required := by
  refine collision 6 8 12 15 30 ?_
  decide +kernel

theorem step134624 : Forces 17 181 17 [1,3,0,12,0,10,14,16,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159405⟩, True.intro⟩, step159406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159407⟩, True.intro⟩, step159408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134625 : Forces 17 181 17 [1,3,0,12,0,10,14,0,11,9,16,6,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b0835639aa325a0e290622394834618830c2),(371,p 0x8506b0835635aa32520e290622394834618830c2),(370,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step134626 : Forces 17 181 17 [1,3,0,12,0,10,14,0,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step106856 : Forces 17 181 16 [1,3,0,12,0,10,14,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134622⟩, True.intro⟩, step134623⟩, True.intro⟩, True.intro⟩, step134624⟩, True.intro⟩, True.intro⟩, step134625⟩, True.intro⟩, step134626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86943 : Forces 17 181 15 [1,3,0,12,0,10,14,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106856
  decide +kernel

theorem step86944 : Forces 17 181 15 [1,3,0,12,0,10,0,14,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(112,p 0x2141ac4272d4316918b41728e622394834618830c2),(450,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(337,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(225,p 0x16b58739c18c6),(786,p 0x39ce)] ?_
  decide +kernel

theorem step86945 : Forces 17 181 15 [1,3,0,12,0,10,0,0,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step86946 : Forces 17 181 15 [1,3,0,12,0,10,0,0,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step71179 : Forces 17 181 14 [1,3,0,12,0,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86941⟩, True.intro⟩, step86942⟩, True.intro⟩, step86943⟩, step86944⟩, True.intro⟩, True.intro⟩, step86945⟩, True.intro⟩, step86946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51955 : Forces 17 181 13 [1,3,0,12,0,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71179
  decide +kernel

theorem step51956 : Forces 17 181 13 [1,3,0,0,12,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(93,p 0x4283588505a872d265928e61472913c718838c2),(154,p 0x42835884e5a86ad265528e612728f34618830c2),(401,p 0x4283587cd5a862d265528e612728f34618830c2),(93,p 0x4283586cc5a862d255524e610728d2c518828c2),(370,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step86947 : Forces 17 181 15 [1,3,0,0,0,10,12,0,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step86948 : Forces 17 181 15 [1,3,14,0,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d431692a520e25061e68a41852082902),(1,p 0xd6b462d62108162108),(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step134627 : Forces 17 181 17 [1,3,0,14,0,10,12,0,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134628 : Forces 17 181 17 [1,3,16,14,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step134629 : Forces 17 181 17 [1,3,0,14,16,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(282,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(57,p 0x8506b0e9ab50c5a4c94838a418420a34618830c2),(508,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(170,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step159409 : Forces 17 181 18 [1,3,0,14,0,10,12,16,11,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159410 : Forces 17 181 18 [1,3,17,14,0,10,12,16,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step159411 : Forces 17 181 18 [1,3,0,14,17,10,12,16,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step159412 : Forces 17 181 18 [1,3,0,14,0,10,12,16,11,9,17,6,0,8,5,2] [] Required := by
  refine priced 5002 [(200,p 0x10a0d6106ac835435a92a41483c718838c2),(178,p 0x42835835ab1e314824418820c2),(311,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step159413 : Forces 17 181 18 [1,3,0,14,0,10,12,16,11,9,0,6,17,8,5,2] [] Required := by
  refine collision 5 8 11 16 38 ?_
  decide +kernel

theorem step134630 : Forces 17 181 17 [1,3,0,14,0,10,12,16,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159410⟩, True.intro⟩, step159411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159412⟩, True.intro⟩, step159413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134631 : Forces 17 181 17 [1,3,0,14,0,10,12,0,11,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134632 : Forces 17 181 17 [1,3,0,14,0,10,12,0,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106857 : Forces 17 181 16 [1,3,0,14,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134628⟩, True.intro⟩, step134629⟩, True.intro⟩, True.intro⟩, step134630⟩, True.intro⟩, True.intro⟩, step134631⟩, True.intro⟩, step134632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86949 : Forces 17 181 15 [1,3,0,14,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106857
  decide +kernel

theorem step134633 : Forces 17 181 17 [1,3,0,0,14,10,12,0,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step134634 : Forces 17 181 17 [1,3,16,0,14,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step134635 : Forces 17 181 17 [1,3,0,16,14,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(282,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(57,p 0x8506b0e9ab50c5a4c94838a418420a34618830c2),(508,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(170,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step134636 : Forces 17 181 17 [1,3,0,0,14,10,12,16,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step134637 : Forces 17 181 17 [1,3,0,0,14,10,12,0,11,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134638 : Forces 17 181 17 [1,3,0,0,14,10,12,0,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step106858 : Forces 17 181 16 [1,3,0,0,14,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134634⟩, step134635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134636⟩, True.intro⟩, True.intro⟩, step134637⟩, True.intro⟩, step134638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86950 : Forces 17 181 15 [1,3,0,0,14,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106858
  decide +kernel

theorem step86951 : Forces 17 181 15 [1,3,0,0,0,10,12,14,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step86952 : Forces 17 181 15 [1,3,0,0,0,10,12,0,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step86953 : Forces 17 181 15 [1,3,0,0,0,10,12,0,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step71180 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86948⟩, step86949⟩, step86950⟩, True.intro⟩, True.intro⟩, step86951⟩, True.intro⟩, True.intro⟩, step86952⟩, True.intro⟩, step86953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51957 : Forces 17 181 13 [1,3,0,0,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71180
  decide +kernel

theorem step51958 : Forces 17 181 13 [1,3,0,0,0,10,0,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x42835884d5a862d231682e51cc4cf34618830c2),(87,p 0x4283587cd5a862d231682a51cc44f34618830c2),(258,p 0x42835874d5a862d231682a51cc44f34518828c2),(259,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(172,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(259,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step51959 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,9,12,6,0,8,5,2] [] Required := by
  refine priced 9998 [(69,p 0x42835841ab20d5106a4cb259cc4cf34618830c2),(412,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(69,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(137,p 0x2141ac20d58d6a8bae51cc44f34618830c2),(69,p 0xd6b489e39cc2c91c318818c2),(515,p 0x35ad2239ce2c91c318818c2),(482,p 0x739c2108)] ?_
  decide +kernel

theorem step51960 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step28493 : Forces 17 181 12 [1,3,0,0,0,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51954⟩, step51955⟩, step51956⟩, True.intro⟩, step51957⟩, step51958⟩, True.intro⟩, True.intro⟩, step51959⟩, True.intro⟩, step51960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28494 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(222,p 0x8506b0835641aa32cae51cc4d134618830c2),(222,p 0x8506b0835641aa32cae51cc45134618830c2),(223,p 0x8506b0835635aa32cae51cc44f34618830c2),(666,p 0x2689e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step28495 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step28496 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step28497 : Forces 17 181 12 [1,3,11,0,0,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step51961 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step51962 : Forces 17 181 13 [1,3,12,11,0,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step51963 : Forces 17 181 13 [1,3,0,11,12,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(115,p 0x42835884e5a8cb2620e54931441883c718838c2),(72,p 0x42835874d5a8cb25a0e4c8314398834518828c2),(632,p 0x42835874d5a8cae520e4c8314398834518828c2),(72,p 0x4283586cc5a8cae520e4c8314398834518828c2),(86,p 0xc98b5154c841c398c24418820c2)] ?_
  decide +kernel

theorem step86954 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step86955 : Forces 17 181 15 [1,3,14,11,0,12,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(667,p 0x2141ac3662d4655290712830f18a40a51852882942),(1333,p 0x1d35ac3262d455321071a2948)] ?_
  decide +kernel

theorem step86956 : Forces 17 181 15 [1,3,0,11,14,12,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(222,p 0x2141ac4272d4659310714830941442083c718838c2),(445,p 0x10a0d61d356a32b948389418420a34518828c2),(222,p 0x10a0d61b316a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134639 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134640 : Forces 17 181 17 [1,3,16,11,0,12,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0d61b316a325250292712930f1ca40a51852882942),(1333,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step134641 : Forces 17 181 17 [1,3,0,11,16,12,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159414 : Forces 17 181 18 [1,3,0,11,0,12,10,14,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step172996 : Forces 17 181 19 [1,3,17,11,0,12,10,14,16,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b3931ca40c51862883142),(4,p 0x42835884d5a862d22d6816b3911ca40c51862883142),(12,p 0x2141ac3a6ad4316916b4111ca40c51852882942),(8,p 0x2135ac3262d42d691e2948),(4,p 0x6b5a64b5a8314a),(2,p 0x1ad68b5ac294a)] ?_
  decide +kernel

theorem step172997 : Forces 17 181 19 [1,3,17,11,18,12,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step172998 : Forces 17 181 19 [1,3,17,11,0,12,10,14,16,9,18,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step172999 : Forces 17 181 19 [1,3,17,11,0,12,10,14,16,9,0,6,18,8,5,2] [] Required := by
  refine collision 1 4 12 15 31 ?_
  decide +kernel

theorem step159415 : Forces 17 181 18 [1,3,17,11,0,12,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172998⟩, True.intro⟩, step172999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159416 : Forces 17 181 18 [1,3,0,11,17,12,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step173000 : Forces 17 181 19 [1,3,0,11,0,12,10,14,16,9,17,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173001 : Forces 17 181 19 [1,3,18,11,0,12,10,14,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step173002 : Forces 17 181 19 [1,3,0,11,18,12,10,14,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step173003 : Forces 17 181 19 [1,3,0,11,0,12,10,14,16,9,17,6,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step159417 : Forces 17 181 18 [1,3,0,11,0,12,10,14,16,9,17,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173001⟩, True.intro⟩, step173002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159418 : Forces 17 181 18 [1,3,0,11,0,12,10,14,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134642 : Forces 17 181 17 [1,3,0,11,0,12,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159415⟩, True.intro⟩, step159416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159417⟩, True.intro⟩, step159418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134643 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134644 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step106859 : Forces 17 181 16 [1,3,0,11,0,12,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134640⟩, True.intro⟩, step134641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134642⟩, True.intro⟩, step134643⟩, True.intro⟩, step134644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86957 : Forces 17 181 15 [1,3,0,11,0,12,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106859
  decide +kernel

theorem step134645 : Forces 17 181 17 [1,3,0,11,0,12,10,0,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134646 : Forces 17 181 17 [1,3,16,11,0,12,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(769,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(385,p 0x2141ac3262d431692a4a0e21061e3148),(1154,p 0x18b588420294a)] ?_
  decide +kernel

theorem step134647 : Forces 17 181 17 [1,3,0,11,16,12,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(282,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(57,p 0x8506b0e9ab50c5a4c94838a418420a34618830c2),(508,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(170,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step159419 : Forces 17 181 18 [1,3,0,11,0,12,10,16,14,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159420 : Forces 17 181 18 [1,3,17,11,0,12,10,16,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48f1ca40a51852882942)] ?_
  decide +kernel

theorem step159421 : Forces 17 181 18 [1,3,0,11,17,12,10,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step159422 : Forces 17 181 18 [1,3,0,11,0,12,10,16,14,9,17,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step159423 : Forces 17 181 18 [1,3,0,11,0,12,10,16,14,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134648 : Forces 17 181 17 [1,3,0,11,0,12,10,16,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159420⟩, True.intro⟩, step159421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159422⟩, True.intro⟩, step159423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134649 : Forces 17 181 17 [1,3,0,11,0,12,10,0,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134650 : Forces 17 181 17 [1,3,0,11,0,12,10,0,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106860 : Forces 17 181 16 [1,3,0,11,0,12,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134646⟩, True.intro⟩, step134647⟩, True.intro⟩, True.intro⟩, step134648⟩, True.intro⟩, True.intro⟩, step134649⟩, True.intro⟩, step134650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86958 : Forces 17 181 15 [1,3,0,11,0,12,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106860
  decide +kernel

theorem step86959 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8db2620e29062241483c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step86960 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step71181 : Forces 17 181 14 [1,3,0,11,0,12,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86955⟩, True.intro⟩, step86956⟩, True.intro⟩, True.intro⟩, step86957⟩, step86958⟩, True.intro⟩, step86959⟩, True.intro⟩, step86960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51964 : Forces 17 181 13 [1,3,0,11,0,12,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71181
  decide +kernel

theorem step86961 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step86962 : Forces 17 181 15 [1,3,14,11,0,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(263,p 0x2141ac3a6ad464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d45ca4a04a4e44f18a40a51852882942),(264,p 0x2141ac3662d45494a089a2948),(2894,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step86963 : Forces 17 181 15 [1,3,0,11,14,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134651 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134652 : Forces 17 181 17 [1,3,16,11,0,14,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0x10a0d61b316a32525029271293111ca40a51852882942),(277,p 0x109cd619316a2a525025271a2948),(1111,p 0x74d6b0c98b51525281a2948),(278,p 0x18b5894a4294a)] ?_
  decide +kernel

theorem step134653 : Forces 17 181 17 [1,3,0,11,16,14,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159424 : Forces 17 181 18 [1,3,0,11,0,14,10,12,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159425 : Forces 17 181 18 [1,3,17,11,0,14,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step159426 : Forces 17 181 18 [1,3,0,11,17,14,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step173004 : Forces 17 181 19 [1,3,0,11,0,14,10,12,16,9,17,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173005 : Forces 17 181 19 [1,3,18,11,0,14,10,12,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step173006 : Forces 17 181 19 [1,3,0,11,18,14,10,12,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 32 ?_
  decide +kernel

theorem step173007 : Forces 17 181 19 [1,3,0,11,0,14,10,12,16,9,17,6,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step159427 : Forces 17 181 18 [1,3,0,11,0,14,10,12,16,9,17,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173005⟩, True.intro⟩, step173006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159428 : Forces 17 181 18 [1,3,0,11,0,14,10,12,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134654 : Forces 17 181 17 [1,3,0,11,0,14,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159425⟩, True.intro⟩, step159426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159427⟩, True.intro⟩, step159428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134655 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134656 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step106861 : Forces 17 181 16 [1,3,0,11,0,14,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134652⟩, True.intro⟩, step134653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134654⟩, True.intro⟩, step134655⟩, True.intro⟩, step134656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86964 : Forces 17 181 15 [1,3,0,11,0,14,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106861
  decide +kernel

theorem step86965 : Forces 17 181 15 [1,3,0,11,0,0,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2)] ?_
  decide +kernel

theorem step86966 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(78,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(348,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(78,p 0x2141ac20d58e6a8c98940b49caa2394834618830c2),(232,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(233,p 0x6b5a5494a0796294824418820c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step86967 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step71182 : Forces 17 181 14 [1,3,0,11,0,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86962⟩, True.intro⟩, step86963⟩, step86964⟩, True.intro⟩, True.intro⟩, step86965⟩, True.intro⟩, step86966⟩, True.intro⟩, step86967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51965 : Forces 17 181 13 [1,3,0,11,0,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71182
  decide +kernel

theorem step51966 : Forces 17 181 13 [1,3,0,11,0,0,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step51967 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(566,p 0x42835841ab20d51b64c41caa241483c618830c2),(377,p 0x1ad6954c841c79a294824418820c2),(378,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step51968 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step28498 : Forces 17 181 12 [1,3,0,11,0,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51962⟩, True.intro⟩, step51963⟩, step51964⟩, True.intro⟩, step51965⟩, step51966⟩, True.intro⟩, step51967⟩, True.intro⟩, step51968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51969 : Forces 17 181 13 [1,3,0,0,11,0,10,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step51970 : Forces 17 181 13 [1,3,12,0,11,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step51971 : Forces 17 181 13 [1,3,0,12,11,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(115,p 0x42835884e5a8cb2620e54931441883c718838c2),(72,p 0x42835874d5a8cb25a0e4c8314398834518828c2),(632,p 0x42835874d5a8cae520e4c8314398834518828c2),(72,p 0x4283586cc5a8cae520e4c8314398834518828c2),(86,p 0xc98b5154c841c398c24418820c2)] ?_
  decide +kernel

theorem step51972 : Forces 17 181 13 [1,3,0,0,11,12,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x4283588505a8db2620e29061482913c718838c2),(371,p 0x4283586cc5a8caa520e250610828d2c518828c2),(370,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step86968 : Forces 17 181 15 [1,3,0,0,11,0,10,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step86969 : Forces 17 181 15 [1,3,14,0,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac3662d464a4a0524e44831468a41852082902),(555,p 0x2141ac3662d45ca4a0524e44831458a41842082102),(1667,p 0x2d6b1294863182108),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step86970 : Forces 17 181 15 [1,3,0,14,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step86971 : Forces 17 181 15 [1,3,0,0,11,14,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(385,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(384,p 0x10a0d61b316a325250292712930d2c518828c2),(769,p 0x18c6)] ?_
  decide +kernel

theorem step86972 : Forces 17 181 15 [1,3,0,0,11,0,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(170,p 0x2141ac4282d4356918b40c59ca9462913c618830c2),(256,p 0x10a0d61b316a18b48c5a0990628f2c518828c2),(510,p 0x8506b0d98b50c5a4990628d2c518828c2),(213,p 0x6b5a64b5a878c62891c318818c2),(85,p 0x192d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step86973 : Forces 17 181 15 [1,3,0,0,11,0,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(110,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(439,p 0x2141ac20d5906a8d98940c49ca9262913c618830c2),(220,p 0x6b5a29290c63091c318818c2),(440,p 0x6b5a25290c63091c318818c2),(220,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step86974 : Forces 17 181 15 [1,3,0,0,11,0,10,12,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step71183 : Forces 17 181 14 [1,3,0,0,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86969⟩, step86970⟩, True.intro⟩, step86971⟩, True.intro⟩, True.intro⟩, step86972⟩, True.intro⟩, step86973⟩, True.intro⟩, step86974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51973 : Forces 17 181 13 [1,3,0,0,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71183
  decide +kernel

theorem step51974 : Forces 17 181 13 [1,3,0,0,11,0,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(280,p 0x4283588505a872d264c41ca9462913c718838c2),(32,p 0x42835874d5a862d25ca41c990628f2c518828c2),(93,p 0x42835874c5a862d25ca41c990628f2c518828c2),(31,p 0x42835874c5a862d25ca41c990628d2c518828c2),(358,p 0x4283586cc5a862d254a41c990628d2c518828c2),(16,p 0x4283586cc5a862d254a41c88e628d2c518828c2),(343,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step51975 : Forces 17 181 13 [1,3,0,0,11,0,10,0,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 4999 [(95,p 0x42835841ab20d51b64c41ca9262913c718838c2),(286,p 0x42835839ab1ad51964a41c990628f34518828c2),(95,p 0x1ad69544841c78c62891c318818c2),(143,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step51976 : Forces 17 181 13 [1,3,0,0,11,0,10,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step28499 : Forces 17 181 12 [1,3,0,0,11,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51970⟩, step51971⟩, True.intro⟩, step51972⟩, True.intro⟩, step51973⟩, step51974⟩, True.intro⟩, step51975⟩, True.intro⟩, step51976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
