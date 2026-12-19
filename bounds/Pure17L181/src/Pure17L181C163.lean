import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75482 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,7,0,10,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step75483 : Forces 17 181 15 [1,3,14,0,0,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step94668 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step94669 : Forces 17 181 16 [1,3,15,14,0,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step94670 : Forces 17 181 16 [1,3,0,14,15,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(208,p 0x2141ac4282d46d92d0714830a41442083c718838c2),(209,p 0x2141ac427ad46592d0714830941442083c718838c2),(208,p 0x10a0d61d316a32b94838a418420a34618830c2),(208,p 0x84e6b0c98b51754941c420c24418820c2)] ?_
  decide +kernel

theorem step94671 : Forces 17 181 16 [1,3,0,14,0,9,12,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10004 [(70,p 0x2141ac4282d46cc4a0624e2d262a41483c718838c2),(210,p 0x2141ac4282d464c4a05a4e29262641483c718838c2),(909,p 0x109cd619316a2e525025271e314824418820c2),(349,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step119372 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step119373 : Forces 17 181 17 [1,3,16,14,0,9,12,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step119374 : Forces 17 181 17 [1,3,0,14,16,9,12,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 10003 [(163,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(81,p 0x10a0d621416a1ab4992d0714830941442083c718838c2),(488,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(81,p 0x42735864c5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step119375 : Forces 17 181 17 [1,3,0,14,0,9,12,16,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 9999 [(217,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(73,p 0x2141ac3662d431692239482c518828c2),(942,p 0x2139ac3262d42d691e314824418820c2),(435,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step119376 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,7,16,10,0,5,6,2] [] Required := by
  refine priced 10004 [(365,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(52,p 0x42835839ab2a520e25061e39482c518828c2),(416,p 0x213dac2a4a0e21061e314824418820c2),(521,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step119377 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,7,0,10,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step94672 : Forces 17 181 16 [1,3,0,14,0,9,12,0,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119373⟩, True.intro⟩, step119374⟩, True.intro⟩, True.intro⟩, step119375⟩, True.intro⟩, True.intro⟩, step119376⟩, True.intro⟩, step119377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94673 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 10005 [(667,p 0x2141ac20d58f6a8cb25a0e290622394834618830c2),(333,p 0x4c8420294a1c318818c2),(1000,p 0x990840529418c6)] ?_
  decide +kernel

theorem step94674 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,7,0,10,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step75484 : Forces 17 181 15 [1,3,0,14,0,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94669⟩, True.intro⟩, step94670⟩, True.intro⟩, True.intro⟩, step94671⟩, step94672⟩, True.intro⟩, step94673⟩, True.intro⟩, step94674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94675 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step94676 : Forces 17 181 16 [1,3,15,0,14,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step94677 : Forces 17 181 16 [1,3,0,15,14,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(208,p 0x2141ac4282d46d92d0714830a41442083c718838c2),(209,p 0x2141ac427ad46592d0714830941442083c718838c2),(208,p 0x10a0d61d316a32b94838a418420a34618830c2),(208,p 0x84e6b0c98b51754941c420c24418820c2)] ?_
  decide +kernel

theorem step119378 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step119379 : Forces 17 181 17 [1,3,16,0,14,9,12,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step119380 : Forces 17 181 17 [1,3,0,16,14,9,12,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109eb519312816938a4984a4a3c618830c2),(1,p 0x42835874c5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step119381 : Forces 17 181 17 [1,3,0,0,14,9,12,15,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step119382 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step119383 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step94678 : Forces 17 181 16 [1,3,0,0,14,9,12,15,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119379⟩, step119380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119381⟩, True.intro⟩, step119382⟩, True.intro⟩, step119383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94679 : Forces 17 181 16 [1,3,0,0,14,9,12,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 10001 [(433,p 0x2141ac4282d43569325a0e29061482913c718838c2),(86,p 0x2141ac3a6ad431692e520e290610828f34618830c2),(174,p 0x109ed619316a16b495250710830d24418820c2),(476,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step94680 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 17 [(1,p 0x2141ac20d5906a8db2620e29061482913c718838c2)] ?_
  decide +kernel

theorem step94681 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,7,0,10,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290612828f34618830c2),(4,p 0x84d5a8cae5a0e290610828f34618830c2),(12,p 0x74d5a8cae520e250610828f34518828c2),(8,p 0x3262d45d5250710830b24418820c2),(4,p 0x192d6a2a89083891c318818c2),(2,p 0xb5ac99084091c318818c2)] ?_
  decide +kernel

theorem step75485 : Forces 17 181 15 [1,3,0,0,14,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94676⟩, step94677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94678⟩, step94679⟩, True.intro⟩, step94680⟩, True.intro⟩, step94681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94682 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step94683 : Forces 17 181 16 [1,3,15,0,0,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(769,p 0x109cd619316a2e525025271e68841842082102),(769,p 0x84e6b0c98b51529281e58841842082102),(770,p 0x35ad325ad429291a2108),(769,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step119384 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119385 : Forces 17 181 17 [1,3,16,15,0,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step119386 : Forces 17 181 17 [1,3,0,15,16,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x8506b10a0b519312816938a498524a3c718838c2),(714,p 0x2139ac3262d45ca4a04a4e24418820c2),(358,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step119387 : Forces 17 181 17 [1,3,0,15,0,9,12,14,16,7,0,10,0,5,6,2] [] Required := by
  refine priced 9999 [(217,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(73,p 0x2141ac3662d431692239482c518828c2),(942,p 0x2139ac3262d42d691e314824418820c2),(435,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step119388 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step119389 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step94684 : Forces 17 181 16 [1,3,0,15,0,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119385⟩, True.intro⟩, step119386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119387⟩, True.intro⟩, step119388⟩, True.intro⟩, step119389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119390 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step119391 : Forces 17 181 17 [1,3,16,0,15,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(833,p 0x42835864c5a8b94940949c68841842082102),(417,p 0x2139ac3262d454a4a068841842082102),(833,p 0xd6b4c96b50a4a42108),(1667,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step119392 : Forces 17 181 17 [1,3,0,16,15,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x8506b10a0b519312816938a498524a3c718838c2),(714,p 0x2139ac3262d45ca4a04a4e24418820c2),(358,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step149858 : Forces 17 181 18 [1,3,0,0,15,9,12,14,16,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step149859 : Forces 17 181 18 [1,3,17,0,15,9,12,14,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step170350 : Forces 17 181 19 [1,3,0,17,15,9,12,14,16,7,0,10,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step170351 : Forces 17 181 19 [1,3,18,17,15,9,12,14,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 2 4 5 8 35 ?_
  decide +kernel

theorem step170352 : Forces 17 181 19 [1,3,0,17,15,9,12,14,16,7,18,10,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step170353 : Forces 17 181 19 [1,3,0,17,15,9,12,14,16,7,0,10,18,5,6,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step149860 : Forces 17 181 18 [1,3,0,17,15,9,12,14,16,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step170350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170352⟩, True.intro⟩, step170353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149861 : Forces 17 181 18 [1,3,0,0,15,9,12,14,16,7,17,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step149862 : Forces 17 181 18 [1,3,0,0,15,9,12,14,16,7,0,10,17,5,6,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step119393 : Forces 17 181 17 [1,3,0,0,15,9,12,14,16,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149859⟩, step149860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149861⟩, True.intro⟩, step149862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119394 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step119395 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step94685 : Forces 17 181 16 [1,3,0,0,15,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119391⟩, step119392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119393⟩, True.intro⟩, step119394⟩, True.intro⟩, step119395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94686 : Forces 17 181 16 [1,3,0,0,0,9,12,14,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 4998 [(104,p 0x2141ac4282d4356918b40c59c5acc5513c718838c2),(521,p 0x42735864c5a85ad23cd24418820c2),(104,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step94687 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 10005 [(155,p 0x2141ac20d5906a8e98940c49c5a4c5513c718838c2),(388,p 0x2141ac20d5906a8c98940b49c524c44f34618830c2),(1007,p 0xd6b452523491c318818c2)] ?_
  decide +kernel

theorem step94688 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,7,0,10,15,5,6,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step75486 : Forces 17 181 15 [1,3,0,0,0,9,12,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94683⟩, step94684⟩, step94685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94686⟩, True.intro⟩, step94687⟩, True.intro⟩, step94688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75487 : Forces 17 181 15 [1,3,0,0,0,9,12,0,14,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step75488 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,7,14,10,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step75489 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,7,0,10,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step58579 : Forces 17 181 14 [1,3,0,0,0,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step75482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75483⟩, step75484⟩, step75485⟩, True.intro⟩, True.intro⟩, step75486⟩, step75487⟩, True.intro⟩, step75488⟩, True.intro⟩, step75489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35122 : Forces 17 181 13 [1,3,0,0,0,9,12,0,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58579
  decide +kernel

theorem step75490 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,7,0,10,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step75491 : Forces 17 181 15 [1,3,14,0,0,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step75492 : Forces 17 181 15 [1,3,0,14,0,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10004 [(385,p 0x42835884e5a8c98941528e622414834618830c2),(769,p 0x42735864c5a8b94941320e61e314824418820c2),(769,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step94689 : Forces 17 181 16 [1,3,0,0,14,9,0,12,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step94690 : Forces 17 181 16 [1,3,15,0,14,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(278,p 0x2141ac4272d464c4a0a94730839478c41862083102),(555,p 0x213dac3262d45ca4a0990730739468841842082102),(278,p 0x2139ac3262d454a4a0890730739458841842082102),(278,p 0x1cd6992d6a2a4a504473982108),(1389,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step94691 : Forces 17 181 16 [1,3,0,15,14,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 9999 [(417,p 0x2141ac4272d464c4a0b94730939441c834618830c2),(416,p 0x2141ac3a62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step119396 : Forces 17 181 17 [1,3,0,0,14,9,15,12,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step149863 : Forces 17 181 18 [1,3,16,0,14,9,15,12,0,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step149864 : Forces 17 181 18 [1,3,16,17,14,9,15,12,0,7,0,10,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step149865 : Forces 17 181 18 [1,3,16,0,14,9,15,12,17,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step149866 : Forces 17 181 18 [1,3,16,0,14,9,15,12,0,7,17,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step149867 : Forces 17 181 18 [1,3,16,0,14,9,15,12,0,7,0,10,17,5,6,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step119397 : Forces 17 181 17 [1,3,16,0,14,9,15,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149865⟩, True.intro⟩, step149866⟩, True.intro⟩, step149867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119398 : Forces 17 181 17 [1,3,0,16,14,9,15,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109eb519312816938a4984a4a3c618830c2),(1,p 0x42835874c5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step119399 : Forces 17 181 17 [1,3,0,0,14,9,15,12,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step119400 : Forces 17 181 17 [1,3,0,0,14,9,15,12,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step119401 : Forces 17 181 17 [1,3,0,0,14,9,15,12,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step94692 : Forces 17 181 16 [1,3,0,0,14,9,15,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119397⟩, step119398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119399⟩, True.intro⟩, step119400⟩, True.intro⟩, step119401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119402 : Forces 17 181 17 [1,3,0,0,14,9,0,12,15,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step119403 : Forces 17 181 17 [1,3,16,0,14,9,0,12,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 9997 [(476,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(476,p 0x84f6b0c98b50b5a4990730739468841842082102),(953,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step119404 : Forces 17 181 17 [1,3,0,16,14,9,0,12,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d621396a18b48c5a0b94730939441c834618830c2),(2,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2),(1,p 0x42735864c5a85ad24c839839ca24418820c2)] ?_
  decide +kernel

theorem step149868 : Forces 17 181 18 [1,3,0,0,14,9,16,12,15,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step170354 : Forces 17 181 19 [1,3,17,0,14,9,16,12,15,7,0,10,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step170355 : Forces 17 181 19 [1,3,17,18,14,9,16,12,15,7,0,10,0,5,6,2] [] Required := by
  refine collision 1 5 5 9 52 ?_
  decide +kernel

theorem step170356 : Forces 17 181 19 [1,3,17,0,14,9,16,12,15,7,18,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step170357 : Forces 17 181 19 [1,3,17,0,14,9,16,12,15,7,0,10,18,5,6,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step149869 : Forces 17 181 18 [1,3,17,0,14,9,16,12,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step170354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170356⟩, True.intro⟩, step170357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149870 : Forces 17 181 18 [1,3,0,17,14,9,16,12,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d621396a18b48c5a05ace34618830c2),(2,p 0x8506b0e9ab50c5a462d034618830c2),(1,p 0x42735864c5a85ad224418820c2)] ?_
  decide +kernel

theorem step149871 : Forces 17 181 18 [1,3,0,0,14,9,16,12,15,7,17,10,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step149872 : Forces 17 181 18 [1,3,0,0,14,9,16,12,15,7,0,10,17,5,6,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step119405 : Forces 17 181 17 [1,3,0,0,14,9,16,12,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149869⟩, step149870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149871⟩, True.intro⟩, step149872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119406 : Forces 17 181 17 [1,3,0,0,14,9,0,12,15,7,16,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step119407 : Forces 17 181 17 [1,3,0,0,14,9,0,12,15,7,0,10,16,5,6,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step94693 : Forces 17 181 16 [1,3,0,0,14,9,0,12,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119403⟩, step119404⟩, True.intro⟩, True.intro⟩, step119405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119406⟩, True.intro⟩, step119407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94694 : Forces 17 181 16 [1,3,0,0,14,9,0,12,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step94695 : Forces 17 181 16 [1,3,0,0,14,9,0,12,0,7,0,10,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step75493 : Forces 17 181 15 [1,3,0,0,14,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94690⟩, step94691⟩, True.intro⟩, True.intro⟩, step94692⟩, True.intro⟩, step94693⟩, True.intro⟩, step94694⟩, True.intro⟩, step94695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94696 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step94697 : Forces 17 181 16 [1,3,15,0,0,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(769,p 0x109cd619316a2e525025271e68841842082102),(769,p 0x84e6b0c98b51529281e58841842082102),(770,p 0x35ad325ad429291a2108),(769,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step119408 : Forces 17 181 17 [1,3,0,15,0,9,14,12,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119409 : Forces 17 181 17 [1,3,16,15,0,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step149873 : Forces 17 181 18 [1,3,0,15,16,9,14,12,0,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step149874 : Forces 17 181 18 [1,3,17,15,16,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step149875 : Forces 17 181 18 [1,3,0,15,16,9,14,12,17,7,0,10,0,5,6,2] [] Required := by
  refine priced 9997 [(312,p 0x10a0d621396a18b48c5a05ace34618830c2),(938,p 0x42735864c5a85ad224418820c2),(625,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step149876 : Forces 17 181 18 [1,3,0,15,16,9,14,12,0,7,17,10,0,5,6,2] [] Required := by
  refine priced 14 [(1,p 0x42835841ab1cd519312816938a4984a4a34618830c2)] ?_
  decide +kernel

theorem step149877 : Forces 17 181 18 [1,3,0,15,16,9,14,12,0,7,0,10,17,5,6,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step119410 : Forces 17 181 17 [1,3,0,15,16,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149875⟩, True.intro⟩, step149876⟩, True.intro⟩, step149877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119411 : Forces 17 181 17 [1,3,0,15,0,9,14,12,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step119412 : Forces 17 181 17 [1,3,0,15,0,9,14,12,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step119413 : Forces 17 181 17 [1,3,0,15,0,9,14,12,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step94698 : Forces 17 181 16 [1,3,0,15,0,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119409⟩, True.intro⟩, step119410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119411⟩, True.intro⟩, step119412⟩, True.intro⟩, step119413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119414 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step149878 : Forces 17 181 18 [1,3,16,0,15,9,14,12,0,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step149879 : Forces 17 181 18 [1,3,16,17,15,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a5250),(3333,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step149880 : Forces 17 181 18 [1,3,16,0,15,9,14,12,17,7,0,10,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step149881 : Forces 17 181 18 [1,3,16,0,15,9,14,12,0,7,17,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step149882 : Forces 17 181 18 [1,3,16,0,15,9,14,12,0,7,0,10,17,5,6,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step119415 : Forces 17 181 17 [1,3,16,0,15,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149880⟩, True.intro⟩, step149881⟩, True.intro⟩, step149882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149883 : Forces 17 181 18 [1,3,0,16,15,9,14,12,0,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step170358 : Forces 17 181 19 [1,3,17,16,15,9,14,12,0,7,0,10,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step170359 : Forces 17 181 19 [1,3,17,16,15,9,14,12,18,7,0,10,0,5,6,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step170360 : Forces 17 181 19 [1,3,17,16,15,9,14,12,0,7,18,10,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step170361 : Forces 17 181 19 [1,3,17,16,15,9,14,12,0,7,0,10,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149884 : Forces 17 181 18 [1,3,17,16,15,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step170358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170359⟩, True.intro⟩, step170360⟩, True.intro⟩, step170361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149885 : Forces 17 181 18 [1,3,0,16,15,9,14,12,17,7,0,10,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step149886 : Forces 17 181 18 [1,3,0,16,15,9,14,12,0,7,17,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step149887 : Forces 17 181 18 [1,3,0,16,15,9,14,12,0,7,0,10,17,5,6,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step119416 : Forces 17 181 17 [1,3,0,16,15,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149885⟩, True.intro⟩, step149886⟩, True.intro⟩, step149887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119417 : Forces 17 181 17 [1,3,0,0,15,9,14,12,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step119418 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step119419 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step94699 : Forces 17 181 16 [1,3,0,0,15,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119415⟩, step119416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119417⟩, True.intro⟩, step119418⟩, True.intro⟩, step119419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94700 : Forces 17 181 16 [1,3,0,0,0,9,14,12,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(3,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step94701 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 10004 [(690,p 0x2141ac20d58e6a8c98940b49c524c44f34618830c2),(344,p 0xd6b452523491c318818c2),(345,p 0x94a459218c6),(345,p 0x1218c6)] ?_
  decide +kernel

theorem step94702 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,7,0,10,15,5,6,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step75494 : Forces 17 181 15 [1,3,0,0,0,9,14,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94697⟩, step94698⟩, step94699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94700⟩, True.intro⟩, step94701⟩, True.intro⟩, step94702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94703 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step94704 : Forces 17 181 16 [1,3,15,0,0,9,0,12,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step94705 : Forces 17 181 16 [1,3,0,15,0,9,0,12,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 10003 [(333,p 0x2141ac4272d4316918b41728e626414834618830c2),(89,p 0x2141ac4272d4316918b41528e622394834618830c2),(45,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(600,p 0x109cd619316a16b49320e61e314824418820c2),(266,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step119420 : Forces 17 181 17 [1,3,0,0,15,9,0,12,14,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step119421 : Forces 17 181 17 [1,3,16,0,15,9,0,12,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 9997 [(476,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(476,p 0x84f6b0c98b50b5a4990730739468841842082102),(953,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step119422 : Forces 17 181 17 [1,3,0,16,15,9,0,12,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d621396a18b48c5a0b94730939441c834618830c2),(2,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2),(1,p 0x42735864c5a85ad24c839839ca24418820c2)] ?_
  decide +kernel

theorem step149888 : Forces 17 181 18 [1,3,0,0,15,9,16,12,14,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step149889 : Forces 17 181 18 [1,3,17,0,15,9,16,12,14,7,0,10,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step149890 : Forces 17 181 18 [1,3,0,17,15,9,16,12,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 9997 [(312,p 0x10a0d621396a18b48c5a05ace34618830c2),(938,p 0x42735864c5a85ad224418820c2),(625,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step149891 : Forces 17 181 18 [1,3,0,0,15,9,16,12,14,7,17,10,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step149892 : Forces 17 181 18 [1,3,0,0,15,9,16,12,14,7,0,10,17,5,6,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step119423 : Forces 17 181 17 [1,3,0,0,15,9,16,12,14,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149889⟩, step149890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149891⟩, True.intro⟩, step149892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119424 : Forces 17 181 17 [1,3,0,0,15,9,0,12,14,7,16,10,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step119425 : Forces 17 181 17 [1,3,0,0,15,9,0,12,14,7,0,10,16,5,6,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step94706 : Forces 17 181 16 [1,3,0,0,15,9,0,12,14,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119421⟩, step119422⟩, True.intro⟩, True.intro⟩, step119423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119424⟩, True.intro⟩, step119425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94707 : Forces 17 181 16 [1,3,0,0,0,9,15,12,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(3,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step94708 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,7,15,10,0,5,6,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d6106ac835435a93259cc4d134618830c2),(151,p 0x8506b083563daa2e51cc44f34618830c2),(909,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step94709 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,7,0,10,15,5,6,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step75495 : Forces 17 181 15 [1,3,0,0,0,9,0,12,14,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94704⟩, step94705⟩, step94706⟩, True.intro⟩, step94707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94708⟩, True.intro⟩, step94709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75496 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,7,14,10,0,5,6,2] [] Required := by
  refine priced 10003 [(556,p 0x42835841ab1cd51931282e51cc45134618830c2),(277,p 0x109cd61729282641cc3cd24418820c2),(278,p 0x1cd69525282239cc3491c318818c2),(278,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step75497 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,7,0,10,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step58580 : Forces 17 181 14 [1,3,0,0,0,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step75490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75491⟩, step75492⟩, step75493⟩, True.intro⟩, step75494⟩, True.intro⟩, step75495⟩, True.intro⟩, step75496⟩, True.intro⟩, step75497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35123 : Forces 17 181 13 [1,3,0,0,0,9,0,12,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58580
  decide +kernel

end Pure17L181
