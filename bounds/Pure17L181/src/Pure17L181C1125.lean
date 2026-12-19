import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90866 : Forces 17 181 15 [1,3,0,0,0,12,9,0,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90867 : Forces 17 181 15 [1,3,14,0,0,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step114722 : Forces 17 181 16 [1,3,0,14,0,12,9,0,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114723 : Forces 17 181 16 [1,3,15,14,0,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step114724 : Forces 17 181 16 [1,3,0,14,15,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10007 [(455,p 0x2141ac4282d46592d0714830941442083c718838c2),(303,p 0x10a0d61b316a32a948389418420a2c518828c2),(151,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step145559 : Forces 17 181 17 [1,3,0,14,0,12,9,15,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145560 : Forces 17 181 17 [1,3,16,14,0,12,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step145561 : Forces 17 181 17 [1,3,0,14,16,12,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145562 : Forces 17 181 17 [1,3,0,14,0,12,9,15,16,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145563 : Forces 17 181 17 [1,3,0,14,0,12,9,15,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145564 : Forces 17 181 17 [1,3,0,14,0,12,9,15,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step114725 : Forces 17 181 16 [1,3,0,14,0,12,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145560⟩, True.intro⟩, step145561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145562⟩, True.intro⟩, step145563⟩, True.intro⟩, step145564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145565 : Forces 17 181 17 [1,3,0,14,0,12,9,0,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145566 : Forces 17 181 17 [1,3,16,14,0,12,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step145567 : Forces 17 181 17 [1,3,0,14,16,12,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145568 : Forces 17 181 17 [1,3,0,14,0,12,9,16,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step167895 : Forces 17 181 18 [1,3,0,14,0,12,9,0,15,10,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167896 : Forces 17 181 18 [1,3,17,14,0,12,9,0,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step176071 : Forces 17 181 19 [1,3,0,14,17,12,9,0,15,10,16,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step176072 : Forces 17 181 19 [1,3,18,14,17,12,9,0,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step176073 : Forces 17 181 19 [1,3,0,14,17,12,9,18,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 43 ?_
  decide +kernel

theorem step176074 : Forces 17 181 19 [1,3,0,14,17,12,9,0,15,10,16,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167897 : Forces 17 181 18 [1,3,0,14,17,12,9,0,15,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167898 : Forces 17 181 18 [1,3,0,14,0,12,9,17,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step167899 : Forces 17 181 18 [1,3,0,14,0,12,9,0,15,10,16,8,17,6,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step145569 : Forces 17 181 17 [1,3,0,14,0,12,9,0,15,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167896⟩, True.intro⟩, step167897⟩, True.intro⟩, True.intro⟩, step167898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145570 : Forces 17 181 17 [1,3,0,14,0,12,9,0,15,10,0,8,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step114726 : Forces 17 181 16 [1,3,0,14,0,12,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145566⟩, True.intro⟩, step145567⟩, True.intro⟩, True.intro⟩, step145568⟩, True.intro⟩, True.intro⟩, step145569⟩, True.intro⟩, step145570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145571 : Forces 17 181 17 [1,3,0,14,0,12,9,0,0,10,15,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step145572 : Forces 17 181 17 [1,3,16,14,0,12,9,0,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step145573 : Forces 17 181 17 [1,3,0,14,16,12,9,0,0,10,15,8,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step145574 : Forces 17 181 17 [1,3,0,14,0,12,9,16,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167900 : Forces 17 181 18 [1,3,0,14,0,12,9,0,16,10,15,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167901 : Forces 17 181 18 [1,3,17,14,0,12,9,0,16,10,15,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167902 : Forces 17 181 18 [1,3,0,14,17,12,9,0,16,10,15,8,0,6,5,2] [] Required := by
  refine priced 17 [(1,p 0x8506b0835641aa1ad499310714830941442083c718838c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step167903 : Forces 17 181 18 [1,3,0,14,0,12,9,17,16,10,15,8,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step167904 : Forces 17 181 18 [1,3,0,14,0,12,9,0,16,10,15,8,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145575 : Forces 17 181 17 [1,3,0,14,0,12,9,0,16,10,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167901⟩, True.intro⟩, step167902⟩, True.intro⟩, True.intro⟩, step167903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145576 : Forces 17 181 17 [1,3,0,14,0,12,9,0,0,10,15,8,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114727 : Forces 17 181 16 [1,3,0,14,0,12,9,0,0,10,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145572⟩, True.intro⟩, step145573⟩, True.intro⟩, True.intro⟩, step145574⟩, step145575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114728 : Forces 17 181 16 [1,3,0,14,0,12,9,0,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90868 : Forces 17 181 15 [1,3,0,14,0,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114723⟩, True.intro⟩, step114724⟩, True.intro⟩, True.intro⟩, step114725⟩, step114726⟩, True.intro⟩, step114727⟩, True.intro⟩, step114728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114729 : Forces 17 181 16 [1,3,0,0,14,12,9,0,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step114730 : Forces 17 181 16 [1,3,15,0,14,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step114731 : Forces 17 181 16 [1,3,0,15,14,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10007 [(455,p 0x2141ac4282d46592d0714830941442083c718838c2),(303,p 0x10a0d61b316a32a948389418420a2c518828c2),(151,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step145577 : Forces 17 181 17 [1,3,0,0,14,12,9,15,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145578 : Forces 17 181 17 [1,3,16,0,14,12,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0x42835864c5a8b94940949c58841842082102),(6,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145579 : Forces 17 181 17 [1,3,0,16,14,12,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145580 : Forces 17 181 17 [1,3,0,0,14,12,9,15,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step145581 : Forces 17 181 17 [1,3,0,0,14,12,9,15,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145582 : Forces 17 181 17 [1,3,0,0,14,12,9,15,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step114732 : Forces 17 181 16 [1,3,0,0,14,12,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145578⟩, step145579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145580⟩, True.intro⟩, step145581⟩, True.intro⟩, step145582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145583 : Forces 17 181 17 [1,3,0,0,14,12,9,0,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145584 : Forces 17 181 17 [1,3,16,0,14,12,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step145585 : Forces 17 181 17 [1,3,0,16,14,12,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145586 : Forces 17 181 17 [1,3,0,0,14,12,9,16,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145587 : Forces 17 181 17 [1,3,0,0,14,12,9,0,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step145588 : Forces 17 181 17 [1,3,0,0,14,12,9,0,15,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step114733 : Forces 17 181 16 [1,3,0,0,14,12,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145584⟩, step145585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145586⟩, True.intro⟩, True.intro⟩, step145587⟩, True.intro⟩, step145588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114734 : Forces 17 181 16 [1,3,0,0,14,12,9,0,0,10,15,8,0,6,5,2] [] Required := by
  refine priced 10007 [(185,p 0x2141ac20d5906a8db2620e2d061482913c718838c2),(371,p 0x2141ac20d5906a8db25a0e29061282913c718838c2),(555,p 0x35ad2a89083891c318818c2)] ?_
  decide +kernel

theorem step114735 : Forces 17 181 16 [1,3,0,0,14,12,9,0,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90869 : Forces 17 181 15 [1,3,0,0,14,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114730⟩, step114731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114732⟩, step114733⟩, True.intro⟩, step114734⟩, True.intro⟩, step114735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114736 : Forces 17 181 16 [1,3,0,0,0,12,9,14,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114737 : Forces 17 181 16 [1,3,15,0,0,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145589 : Forces 17 181 17 [1,3,0,15,0,12,9,14,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145590 : Forces 17 181 17 [1,3,16,15,0,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step145591 : Forces 17 181 17 [1,3,0,15,16,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step145592 : Forces 17 181 17 [1,3,0,15,0,12,9,14,16,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step167905 : Forces 17 181 18 [1,3,0,15,0,12,9,14,0,10,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step167906 : Forces 17 181 18 [1,3,17,15,0,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step176075 : Forces 17 181 19 [1,3,0,15,17,12,9,14,0,10,16,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176076 : Forces 17 181 19 [1,3,18,15,17,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step176077 : Forces 17 181 19 [1,3,0,15,17,12,9,14,18,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step176078 : Forces 17 181 19 [1,3,0,15,17,12,9,14,0,10,16,8,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step167907 : Forces 17 181 18 [1,3,0,15,17,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176079 : Forces 17 181 19 [1,3,0,15,0,12,9,14,17,10,16,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step176080 : Forces 17 181 19 [1,3,18,15,0,12,9,14,17,10,16,8,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step177547 : Forces 17 181 20 [1,3,0,15,18,12,9,14,17,10,16,8,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177548 : Forces 17 181 20 [1,3,19,15,18,12,9,14,17,10,16,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step177549 : Forces 17 181 20 [1,3,0,15,18,12,9,14,17,10,16,8,19,6,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step176081 : Forces 17 181 19 [1,3,0,15,18,12,9,14,17,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step177547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176082 : Forces 17 181 19 [1,3,0,15,0,12,9,14,17,10,16,8,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step167908 : Forces 17 181 18 [1,3,0,15,0,12,9,14,17,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176080⟩, True.intro⟩, step176081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167909 : Forces 17 181 18 [1,3,0,15,0,12,9,14,0,10,16,8,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step145593 : Forces 17 181 17 [1,3,0,15,0,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167906⟩, True.intro⟩, step167907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145594 : Forces 17 181 17 [1,3,0,15,0,12,9,14,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114738 : Forces 17 181 16 [1,3,0,15,0,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145590⟩, True.intro⟩, step145591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145592⟩, True.intro⟩, step145593⟩, True.intro⟩, step145594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145595 : Forces 17 181 17 [1,3,0,0,15,12,9,14,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145596 : Forces 17 181 17 [1,3,16,0,15,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0x42835864c5a8b94940949c58841842082102),(6,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145597 : Forces 17 181 17 [1,3,0,16,15,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step167910 : Forces 17 181 18 [1,3,0,0,15,12,9,14,16,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step167911 : Forces 17 181 18 [1,3,17,0,15,12,9,14,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167912 : Forces 17 181 18 [1,3,0,17,15,12,9,14,16,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step167913 : Forces 17 181 18 [1,3,0,0,15,12,9,14,16,10,17,8,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step167914 : Forces 17 181 18 [1,3,0,0,15,12,9,14,16,10,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step145598 : Forces 17 181 17 [1,3,0,0,15,12,9,14,16,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167911⟩, step167912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167913⟩, True.intro⟩, step167914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167915 : Forces 17 181 18 [1,3,0,0,15,12,9,14,0,10,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step167916 : Forces 17 181 18 [1,3,17,0,15,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167917 : Forces 17 181 18 [1,3,0,17,15,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167918 : Forces 17 181 18 [1,3,0,0,15,12,9,14,17,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167919 : Forces 17 181 18 [1,3,0,0,15,12,9,14,0,10,16,8,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step145599 : Forces 17 181 17 [1,3,0,0,15,12,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167916⟩, step167917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145600 : Forces 17 181 17 [1,3,0,0,15,12,9,14,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114739 : Forces 17 181 16 [1,3,0,0,15,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145596⟩, step145597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145598⟩, True.intro⟩, step145599⟩, True.intro⟩, step145600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145601 : Forces 17 181 17 [1,3,0,0,0,12,9,14,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145602 : Forces 17 181 17 [1,3,16,0,0,12,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145603 : Forces 17 181 17 [1,3,0,16,0,12,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step167920 : Forces 17 181 18 [1,3,0,0,16,12,9,14,15,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step167921 : Forces 17 181 18 [1,3,17,0,16,12,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167922 : Forces 17 181 18 [1,3,0,17,16,12,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a45ad02c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step167923 : Forces 17 181 18 [1,3,0,0,16,12,9,14,15,10,17,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167924 : Forces 17 181 18 [1,3,0,0,16,12,9,14,15,10,0,8,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step145604 : Forces 17 181 17 [1,3,0,0,16,12,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167921⟩, step167922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167923⟩, True.intro⟩, step167924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145605 : Forces 17 181 17 [1,3,0,0,0,12,9,14,15,10,16,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b563cd24418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step145606 : Forces 17 181 17 [1,3,0,0,0,12,9,14,15,10,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114740 : Forces 17 181 16 [1,3,0,0,0,12,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145602⟩, step145603⟩, step145604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145605⟩, True.intro⟩, step145606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114741 : Forces 17 181 16 [1,3,0,0,0,12,9,14,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114742 : Forces 17 181 16 [1,3,0,0,0,12,9,14,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90870 : Forces 17 181 15 [1,3,0,0,0,12,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114737⟩, step114738⟩, step114739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114740⟩, True.intro⟩, step114741⟩, True.intro⟩, step114742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114743 : Forces 17 181 16 [1,3,0,0,0,12,9,0,14,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114744 : Forces 17 181 16 [1,3,15,0,0,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step145607 : Forces 17 181 17 [1,3,0,15,0,12,9,0,14,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145608 : Forces 17 181 17 [1,3,16,15,0,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step145609 : Forces 17 181 17 [1,3,0,15,16,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a4a948389418420a2c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145610 : Forces 17 181 17 [1,3,0,15,0,12,9,16,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145611 : Forces 17 181 17 [1,3,0,15,0,12,9,0,14,10,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145612 : Forces 17 181 17 [1,3,0,15,0,12,9,0,14,10,0,8,16,6,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step114745 : Forces 17 181 16 [1,3,0,15,0,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145608⟩, True.intro⟩, step145609⟩, True.intro⟩, True.intro⟩, step145610⟩, True.intro⟩, True.intro⟩, step145611⟩, True.intro⟩, step145612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145613 : Forces 17 181 17 [1,3,0,0,15,12,9,0,14,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145614 : Forces 17 181 17 [1,3,16,0,15,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step145615 : Forces 17 181 17 [1,3,0,16,15,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a4a948389418420a2c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step167925 : Forces 17 181 18 [1,3,0,0,15,12,9,16,14,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step167926 : Forces 17 181 18 [1,3,17,0,15,12,9,16,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167927 : Forces 17 181 18 [1,3,0,17,15,12,9,16,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step167928 : Forces 17 181 18 [1,3,0,0,15,12,9,16,14,10,17,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167929 : Forces 17 181 18 [1,3,0,0,15,12,9,16,14,10,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step145616 : Forces 17 181 17 [1,3,0,0,15,12,9,16,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167926⟩, step167927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167928⟩, True.intro⟩, step167929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145617 : Forces 17 181 17 [1,3,0,0,15,12,9,0,14,10,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145618 : Forces 17 181 17 [1,3,0,0,15,12,9,0,14,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114746 : Forces 17 181 16 [1,3,0,0,15,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145614⟩, step145615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145616⟩, True.intro⟩, True.intro⟩, step145617⟩, True.intro⟩, step145618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114747 : Forces 17 181 16 [1,3,0,0,0,12,9,15,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step145619 : Forces 17 181 17 [1,3,0,0,0,12,9,0,14,10,15,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step145620 : Forces 17 181 17 [1,3,16,0,0,12,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step167930 : Forces 17 181 18 [1,3,0,16,0,12,9,0,14,10,15,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167931 : Forces 17 181 18 [1,3,17,16,0,12,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 33 ?_
  decide +kernel

theorem step167932 : Forces 17 181 18 [1,3,0,16,17,12,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 33 ?_
  decide +kernel

theorem step167933 : Forces 17 181 18 [1,3,0,16,0,12,9,17,14,10,15,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab1e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step167934 : Forces 17 181 18 [1,3,0,16,0,12,9,0,14,10,15,8,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145621 : Forces 17 181 17 [1,3,0,16,0,12,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167931⟩, True.intro⟩, step167932⟩, True.intro⟩, True.intro⟩, step167933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145622 : Forces 17 181 17 [1,3,0,0,16,12,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step145623 : Forces 17 181 17 [1,3,0,0,0,12,9,16,14,10,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step145624 : Forces 17 181 17 [1,3,0,0,0,12,9,0,14,10,15,8,16,6,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step114748 : Forces 17 181 16 [1,3,0,0,0,12,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145620⟩, step145621⟩, step145622⟩, True.intro⟩, True.intro⟩, step145623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114749 : Forces 17 181 16 [1,3,0,0,0,12,9,0,14,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90871 : Forces 17 181 15 [1,3,0,0,0,12,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114744⟩, step114745⟩, step114746⟩, True.intro⟩, True.intro⟩, step114747⟩, True.intro⟩, True.intro⟩, step114748⟩, True.intro⟩, step114749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90872 : Forces 17 181 15 [1,3,0,0,0,12,9,0,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 101 [(4,p 0x42835841ab20d51b64c41c520c4d13c718838c2),(2,p 0x42835841ab1ad5195ca41c4a0c44f34518828c2),(7,p 0xd6b4aa2420e2c91c318818c2),(3,p 0x4c84202108)] ?_
  decide +kernel

theorem step90873 : Forces 17 181 15 [1,3,0,0,0,12,9,0,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71737 : Forces 17 181 14 [1,3,0,0,0,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90867⟩, step90868⟩, step90869⟩, True.intro⟩, True.intro⟩, step90870⟩, step90871⟩, True.intro⟩, step90872⟩, True.intro⟩, step90873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53805 : Forces 17 181 13 [1,3,0,0,0,12,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71737
  decide +kernel

theorem step90874 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90875 : Forces 17 181 15 [1,3,14,0,0,0,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step90876 : Forces 17 181 15 [1,3,0,14,0,0,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x4283587cd5a8c96940a49c9a239482c518828c2),(714,p 0x42835874c5a8c96940a49c9a239482c518828c2),(477,p 0x5ad625291a294a1c318818c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step90877 : Forces 17 181 15 [1,3,0,0,14,0,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x4283587cd5a8c96940a49c990628f2c518828c2),(714,p 0x42835874c5a8c96940a49c990628f2c518828c2),(477,p 0x5ad625290c63091c318818c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step114750 : Forces 17 181 16 [1,3,0,0,0,14,9,12,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114751 : Forces 17 181 16 [1,3,15,0,0,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145625 : Forces 17 181 17 [1,3,0,15,0,14,9,12,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145626 : Forces 17 181 17 [1,3,16,15,0,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step145627 : Forces 17 181 17 [1,3,0,15,16,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step145628 : Forces 17 181 17 [1,3,0,15,0,14,9,12,16,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step167935 : Forces 17 181 18 [1,3,0,15,0,14,9,12,0,10,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step167936 : Forces 17 181 18 [1,3,17,15,0,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step176083 : Forces 17 181 19 [1,3,0,15,17,14,9,12,0,10,16,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176084 : Forces 17 181 19 [1,3,18,15,17,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step176085 : Forces 17 181 19 [1,3,0,15,17,14,9,12,18,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step176086 : Forces 17 181 19 [1,3,0,15,17,14,9,12,0,10,16,8,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step167937 : Forces 17 181 18 [1,3,0,15,17,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167938 : Forces 17 181 18 [1,3,0,15,0,14,9,12,17,10,16,8,0,6,5,2] [] Required := by
  refine priced 10000 [(769,p 0x42835839ab2239482c518828c2),(385,p 0x2139ac1e294824418820c2),(769,p 0x529418c6)] ?_
  decide +kernel

theorem step167939 : Forces 17 181 18 [1,3,0,15,0,14,9,12,0,10,16,8,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step145629 : Forces 17 181 17 [1,3,0,15,0,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167936⟩, True.intro⟩, step167937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145630 : Forces 17 181 17 [1,3,0,15,0,14,9,12,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114752 : Forces 17 181 16 [1,3,0,15,0,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145626⟩, True.intro⟩, step145627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145628⟩, True.intro⟩, step145629⟩, True.intro⟩, step145630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145631 : Forces 17 181 17 [1,3,0,0,15,14,9,12,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145632 : Forces 17 181 17 [1,3,16,0,15,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b109ab5192d2814938949878a41852082902),(2,p 0x8506b0e98b519292814938949868a41852082902),(5,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145633 : Forces 17 181 17 [1,3,0,16,15,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step145634 : Forces 17 181 17 [1,3,0,0,15,14,9,12,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step167940 : Forces 17 181 18 [1,3,0,0,15,14,9,12,0,10,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step167941 : Forces 17 181 18 [1,3,17,0,15,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step176087 : Forces 17 181 19 [1,3,0,17,15,14,9,12,0,10,16,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176088 : Forces 17 181 19 [1,3,18,17,15,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step176089 : Forces 17 181 19 [1,3,0,17,15,14,9,12,18,10,16,8,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b542c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step176090 : Forces 17 181 19 [1,3,0,17,15,14,9,12,0,10,16,8,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step167942 : Forces 17 181 18 [1,3,0,17,15,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167943 : Forces 17 181 18 [1,3,0,0,15,14,9,12,17,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step167944 : Forces 17 181 18 [1,3,0,0,15,14,9,12,0,10,16,8,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step145635 : Forces 17 181 17 [1,3,0,0,15,14,9,12,0,10,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167941⟩, step167942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145636 : Forces 17 181 17 [1,3,0,0,15,14,9,12,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114753 : Forces 17 181 16 [1,3,0,0,15,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145632⟩, step145633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145634⟩, True.intro⟩, step145635⟩, True.intro⟩, step145636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114754 : Forces 17 181 16 [1,3,0,0,0,14,9,12,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 4999 [(294,p 0x4283586cc5a862d23cd24418820c2),(294,p 0x42835864c5a85ad23cd24418820c2),(1471,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step114755 : Forces 17 181 16 [1,3,0,0,0,14,9,12,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114756 : Forces 17 181 16 [1,3,0,0,0,14,9,12,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step90878 : Forces 17 181 15 [1,3,0,0,0,14,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114751⟩, step114752⟩, step114753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114754⟩, True.intro⟩, step114755⟩, True.intro⟩, step114756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90879 : Forces 17 181 15 [1,3,0,0,0,0,9,12,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(102,p 0x42835884d5a862d2316816b39544f2c518828c2),(714,p 0x2141ac3662d4316916b41344f2c518828c2),(204,p 0x2141ac3662d4316916b41344d2c418820c2),(409,p 0xd6b4c96b50f2c91c318818c2)] ?_
  decide +kernel

theorem step90880 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90881 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71738 : Forces 17 181 14 [1,3,0,0,0,0,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90875⟩, step90876⟩, step90877⟩, step90878⟩, True.intro⟩, True.intro⟩, step90879⟩, True.intro⟩, step90880⟩, True.intro⟩, step90881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53806 : Forces 17 181 13 [1,3,0,0,0,0,9,12,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71738
  decide +kernel

end Pure17L181
