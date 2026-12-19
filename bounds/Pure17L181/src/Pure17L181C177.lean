import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75746 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,7,0,9,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step75747 : Forces 17 181 15 [1,3,14,0,12,0,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step75748 : Forces 17 181 15 [1,3,0,14,12,0,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8cae520e4c8314398834518828c2),(1,p 0xb5ac990840631818c6)] ?_
  decide +kernel

theorem step95116 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step95117 : Forces 17 181 16 [1,3,15,0,12,14,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d619316a2ea92838841868a41842082102),(1,p 0xe6b4c96b51544841c2108),(2,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step95118 : Forces 17 181 16 [1,3,0,15,12,14,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10001 [(469,p 0x2141ac4282d46592d0714830941442083c718838c2),(312,p 0x10a0d619316a32a948389418420a2c518828c2),(156,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step119897 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step150216 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step150217 : Forces 17 181 18 [1,3,16,17,12,14,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step150218 : Forces 17 181 18 [1,3,16,0,12,14,10,15,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step150219 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step150220 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step119898 : Forces 17 181 17 [1,3,16,0,12,14,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150218⟩, True.intro⟩, step150219⟩, True.intro⟩, step150220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119899 : Forces 17 181 17 [1,3,0,16,12,14,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step150221 : Forces 17 181 18 [1,3,0,0,12,14,10,15,16,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step170478 : Forces 17 181 19 [1,3,17,0,12,14,10,15,16,7,0,9,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step170479 : Forces 17 181 19 [1,3,17,18,12,14,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step170480 : Forces 17 181 19 [1,3,17,0,12,14,10,15,16,7,18,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step170481 : Forces 17 181 19 [1,3,17,0,12,14,10,15,16,7,0,9,18,5,6,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step150222 : Forces 17 181 18 [1,3,17,0,12,14,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step170478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170480⟩, True.intro⟩, step170481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150223 : Forces 17 181 18 [1,3,0,17,12,14,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step150224 : Forces 17 181 18 [1,3,0,0,12,14,10,15,16,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step150225 : Forces 17 181 18 [1,3,0,0,12,14,10,15,16,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step119900 : Forces 17 181 17 [1,3,0,0,12,14,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150222⟩, step150223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150224⟩, True.intro⟩, step150225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119901 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step119902 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step95119 : Forces 17 181 16 [1,3,0,0,12,14,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119898⟩, step119899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119900⟩, True.intro⟩, step119901⟩, True.intro⟩, step119902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119903 : Forces 17 181 17 [1,3,0,0,12,14,10,0,15,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step150226 : Forces 17 181 18 [1,3,16,0,12,14,10,0,15,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step150227 : Forces 17 181 18 [1,3,16,17,12,14,10,0,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step170482 : Forces 17 181 19 [1,3,16,0,12,14,10,17,15,7,0,9,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step170483 : Forces 17 181 19 [1,3,16,18,12,14,10,17,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 5 6 10 49 ?_
  decide +kernel

theorem step170484 : Forces 17 181 19 [1,3,16,0,12,14,10,17,15,7,18,9,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step170485 : Forces 17 181 19 [1,3,16,0,12,14,10,17,15,7,0,9,18,5,6,2] [] Required := by
  refine collision 7 9 11 14 32 ?_
  decide +kernel

theorem step150228 : Forces 17 181 18 [1,3,16,0,12,14,10,17,15,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step170482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170484⟩, True.intro⟩, step170485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150229 : Forces 17 181 18 [1,3,16,0,12,14,10,0,15,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step150230 : Forces 17 181 18 [1,3,16,0,12,14,10,0,15,7,0,9,17,5,6,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step119904 : Forces 17 181 17 [1,3,16,0,12,14,10,0,15,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150228⟩, True.intro⟩, True.intro⟩, step150229⟩, True.intro⟩, step150230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119905 : Forces 17 181 17 [1,3,0,16,12,14,10,0,15,7,0,9,0,5,6,2] [] Required := by
  refine priced 10000 [(156,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(195,p 0x10a0d621416a1ab4992d0714830941442083c718838c2),(448,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(234,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step119906 : Forces 17 181 17 [1,3,0,0,12,14,10,16,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step119907 : Forces 17 181 17 [1,3,0,0,12,14,10,0,15,7,16,9,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step119908 : Forces 17 181 17 [1,3,0,0,12,14,10,0,15,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step95120 : Forces 17 181 16 [1,3,0,0,12,14,10,0,15,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119904⟩, step119905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119906⟩, True.intro⟩, True.intro⟩, step119907⟩, True.intro⟩, step119908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95121 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step95122 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,7,0,9,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75749 : Forces 17 181 15 [1,3,0,0,12,14,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95117⟩, step95118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95119⟩, step95120⟩, True.intro⟩, step95121⟩, True.intro⟩, step95122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95123 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step95124 : Forces 17 181 16 [1,3,15,0,12,0,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(1,p 0x1ad6972d6a1294863182108),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step95125 : Forces 17 181 16 [1,3,0,15,12,0,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step119909 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step119910 : Forces 17 181 17 [1,3,16,0,12,15,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab5192d2814938949878a41852082902),(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step119911 : Forces 17 181 17 [1,3,0,16,12,15,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step119912 : Forces 17 181 17 [1,3,0,0,12,15,10,14,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step119913 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step119914 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step95126 : Forces 17 181 16 [1,3,0,0,12,15,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119910⟩, step119911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119912⟩, True.intro⟩, step119913⟩, True.intro⟩, step119914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95127 : Forces 17 181 16 [1,3,0,0,12,0,10,14,15,7,0,9,0,5,6,2] [] Required := by
  refine priced 99 [(1,p 0x2141ac4272d4316918b40b59ca92628f34518828c2),(2,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(5,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(8,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step95128 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step95129 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,7,0,9,15,5,6,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step75750 : Forces 17 181 15 [1,3,0,0,12,0,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95124⟩, step95125⟩, True.intro⟩, step95126⟩, True.intro⟩, True.intro⟩, step95127⟩, True.intro⟩, step95128⟩, True.intro⟩, step95129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75751 : Forces 17 181 15 [1,3,0,0,12,0,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 9996 [(123,p 0x4283588505a872d264c41ca9462913c718838c2),(371,p 0x42835874d5a862d25ca41c990628f2c518828c2),(370,p 0x42835874c5a862d25ca41c990628f2c518828c2),(494,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step75752 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,7,14,9,0,5,6,2] [] Required := by
  refine priced 9996 [(256,p 0x42835841ab20d51b64c41ca9462913c718838c2),(513,p 0x42835839ab1ad5195ca41c990628f2c518828c2),(513,p 0x1321080c63091c318818c2)] ?_
  decide +kernel

theorem step75753 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,7,0,9,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step58612 : Forces 17 181 14 [1,3,0,0,12,0,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step75746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75747⟩, step75748⟩, True.intro⟩, step75749⟩, True.intro⟩, step75750⟩, step75751⟩, True.intro⟩, step75752⟩, True.intro⟩, step75753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35256 : Forces 17 181 13 [1,3,0,0,12,0,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58612
  decide +kernel

theorem step75754 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,7,0,9,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step75755 : Forces 17 181 15 [1,3,14,0,0,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step95130 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step95131 : Forces 17 181 16 [1,3,15,14,0,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4655290710830f18a40a51852882942),(1,p 0x5ad64c8420294a)] ?_
  decide +kernel

theorem step95132 : Forces 17 181 16 [1,3,0,14,15,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4282d46592d0714830941442083c718838c2),(1,p 0x10a0d61b316a32a948389418420a2c518828c2),(1,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step119915 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119916 : Forces 17 181 17 [1,3,16,14,0,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 9999 [(385,p 0x2141ac3262d45ca4a04a4e3c62902946),(384,p 0x109cd619316a2e525025271e2948),(769,p 0x84e6b0c98b51525281e2948),(3077,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step150231 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step150232 : Forces 17 181 18 [1,3,17,14,16,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a),(508,p 0x4283586cc5a8c94940a49c4a4c),(678,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step150233 : Forces 17 181 18 [1,3,0,14,16,12,10,15,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step150234 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,7,17,9,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312818938a4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step150235 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step119917 : Forces 17 181 17 [1,3,0,14,16,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150233⟩, True.intro⟩, step150234⟩, True.intro⟩, step150235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150236 : Forces 17 181 18 [1,3,0,14,0,12,10,15,16,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step150237 : Forces 17 181 18 [1,3,17,14,0,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step150238 : Forces 17 181 18 [1,3,0,14,17,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step170486 : Forces 17 181 19 [1,3,0,14,0,12,10,15,16,7,17,9,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step170487 : Forces 17 181 19 [1,3,18,14,0,12,10,15,16,7,17,9,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step170488 : Forces 17 181 19 [1,3,0,14,18,12,10,15,16,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 7 8 11 40 ?_
  decide +kernel

theorem step170489 : Forces 17 181 19 [1,3,0,14,0,12,10,15,16,7,17,9,18,5,6,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step150239 : Forces 17 181 18 [1,3,0,14,0,12,10,15,16,7,17,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step170486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170487⟩, True.intro⟩, step170488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150240 : Forces 17 181 18 [1,3,0,14,0,12,10,15,16,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119918 : Forces 17 181 17 [1,3,0,14,0,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150237⟩, True.intro⟩, step150238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150239⟩, True.intro⟩, step150240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119919 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step119920 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step95133 : Forces 17 181 16 [1,3,0,14,0,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119916⟩, True.intro⟩, step119917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119918⟩, True.intro⟩, step119919⟩, True.intro⟩, step119920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95134 : Forces 17 181 16 [1,3,0,14,0,12,10,0,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step95135 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95136 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,7,0,9,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step75756 : Forces 17 181 15 [1,3,0,14,0,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95131⟩, True.intro⟩, step95132⟩, True.intro⟩, True.intro⟩, step95133⟩, step95134⟩, True.intro⟩, step95135⟩, True.intro⟩, step95136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95137 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step95138 : Forces 17 181 16 [1,3,15,0,14,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d619316a2ea92838841868a41842082102),(1,p 0xe6b4c96b51544841c2108),(2,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step95139 : Forces 17 181 16 [1,3,0,15,14,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4282d46592d0714830941442083c718838c2),(1,p 0x10a0d61b316a32a948389418420a2c518828c2),(1,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step119921 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step150241 : Forces 17 181 18 [1,3,16,0,14,12,10,15,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step150242 : Forces 17 181 18 [1,3,16,17,14,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step150243 : Forces 17 181 18 [1,3,16,0,14,12,10,15,17,7,0,9,0,5,6,2] [] Required := by
  refine priced 10000 [(1176,p 0x8506b0c98b50b5a468841842082102),(589,p 0x6b5a64b5a82108),(2353,p 0xb5ac2108)] ?_
  decide +kernel

theorem step150244 : Forces 17 181 18 [1,3,16,0,14,12,10,15,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step150245 : Forces 17 181 18 [1,3,16,0,14,12,10,15,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119922 : Forces 17 181 17 [1,3,16,0,14,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150243⟩, True.intro⟩, step150244⟩, True.intro⟩, step150245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119923 : Forces 17 181 17 [1,3,0,16,14,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step150246 : Forces 17 181 18 [1,3,0,0,14,12,10,15,16,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step170490 : Forces 17 181 19 [1,3,17,0,14,12,10,15,16,7,0,9,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step170491 : Forces 17 181 19 [1,3,17,18,14,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step170492 : Forces 17 181 19 [1,3,17,0,14,12,10,15,16,7,18,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step170493 : Forces 17 181 19 [1,3,17,0,14,12,10,15,16,7,0,9,18,5,6,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step150247 : Forces 17 181 18 [1,3,17,0,14,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step170490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170492⟩, True.intro⟩, step170493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150248 : Forces 17 181 18 [1,3,0,17,14,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step150249 : Forces 17 181 18 [1,3,0,0,14,12,10,15,16,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step150250 : Forces 17 181 18 [1,3,0,0,14,12,10,15,16,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119924 : Forces 17 181 17 [1,3,0,0,14,12,10,15,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150247⟩, step150248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150249⟩, True.intro⟩, step150250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119925 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step119926 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step95140 : Forces 17 181 16 [1,3,0,0,14,12,10,15,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119922⟩, step119923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119924⟩, True.intro⟩, step119925⟩, True.intro⟩, step119926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95141 : Forces 17 181 16 [1,3,0,0,14,12,10,0,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step95142 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95143 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,7,0,9,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75757 : Forces 17 181 15 [1,3,0,0,14,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95138⟩, step95139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95140⟩, step95141⟩, True.intro⟩, step95142⟩, True.intro⟩, step95143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95144 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step95145 : Forces 17 181 16 [1,3,15,0,0,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10000 [(769,p 0x109cd619316a2e525025271e68841842082102),(769,p 0x84e6b0c98b51529281e58841842082102),(770,p 0x35ad325ad429291a2108),(769,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step119927 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119928 : Forces 17 181 17 [1,3,16,15,0,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 9999 [(385,p 0x2141ac3262d45ca4a04a4e3c62902946),(384,p 0x109cd619316a2e525025271e2948),(769,p 0x84e6b0c98b51525281e2948),(3077,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step150251 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step150252 : Forces 17 181 18 [1,3,17,15,16,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step150253 : Forces 17 181 18 [1,3,0,15,16,12,10,14,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step150254 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step150255 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step119929 : Forces 17 181 17 [1,3,0,15,16,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150253⟩, True.intro⟩, step150254⟩, True.intro⟩, step150255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150256 : Forces 17 181 18 [1,3,0,15,0,12,10,14,16,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step150257 : Forces 17 181 18 [1,3,17,15,0,12,10,14,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step170494 : Forces 17 181 19 [1,3,0,15,17,12,10,14,16,7,0,9,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step170495 : Forces 17 181 19 [1,3,18,15,17,12,10,14,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step176737 : Forces 17 181 20 [1,3,0,15,17,12,10,14,16,7,18,9,0,5,6,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step176738 : Forces 17 181 20 [1,3,19,15,17,12,10,14,16,7,18,9,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step176739 : Forces 17 181 20 [1,3,0,15,17,12,10,14,16,7,18,9,19,5,6,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step170496 : Forces 17 181 19 [1,3,0,15,17,12,10,14,16,7,18,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step176737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170497 : Forces 17 181 19 [1,3,0,15,17,12,10,14,16,7,0,9,18,5,6,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step150258 : Forces 17 181 18 [1,3,0,15,17,12,10,14,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step170494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170496⟩, True.intro⟩, step170497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150259 : Forces 17 181 18 [1,3,0,15,0,12,10,14,16,7,17,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step150260 : Forces 17 181 18 [1,3,0,15,0,12,10,14,16,7,0,9,17,5,6,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step119930 : Forces 17 181 17 [1,3,0,15,0,12,10,14,16,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150257⟩, True.intro⟩, step150258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150259⟩, True.intro⟩, step150260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150261 : Forces 17 181 18 [1,3,0,15,0,12,10,14,0,7,16,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step150262 : Forces 17 181 18 [1,3,17,15,0,12,10,14,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 32 ?_
  decide +kernel

theorem step150263 : Forces 17 181 18 [1,3,0,15,17,12,10,14,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step150264 : Forces 17 181 18 [1,3,0,15,0,12,10,14,17,7,16,9,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step150265 : Forces 17 181 18 [1,3,0,15,0,12,10,14,0,7,16,9,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119931 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,7,16,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150262⟩, True.intro⟩, step150263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119932 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step95146 : Forces 17 181 16 [1,3,0,15,0,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119928⟩, True.intro⟩, step119929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119930⟩, True.intro⟩, step119931⟩, True.intro⟩, step119932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119933 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step119934 : Forces 17 181 17 [1,3,16,0,15,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10003 [(143,p 0x10a0d621416a3262502d2714930949488e41872083902),(857,p 0x42835864c5a8b94940949c68841842082102),(429,p 0xe6b4c96b50a4a42108),(2000,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step150266 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step150267 : Forces 17 181 18 [1,3,17,16,15,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step150268 : Forces 17 181 18 [1,3,0,16,15,12,10,14,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step150269 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step150270 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119935 : Forces 17 181 17 [1,3,0,16,15,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150268⟩, True.intro⟩, step150269⟩, True.intro⟩, step150270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119936 : Forces 17 181 17 [1,3,0,0,15,12,10,14,16,7,0,9,0,5,6,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step119937 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,7,16,9,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac835464c4a0624e2d261492913c718838c2),(1,p 0x10a0d6106ac7b5464c4a05a4e292612929134618830c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step119938 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step95147 : Forces 17 181 16 [1,3,0,0,15,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119934⟩, step119935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119936⟩, True.intro⟩, step119937⟩, True.intro⟩, step119938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95148 : Forces 17 181 16 [1,3,0,0,0,12,10,14,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step95149 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step95150 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,7,0,9,15,5,6,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step75758 : Forces 17 181 15 [1,3,0,0,0,12,10,14,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95145⟩, step95146⟩, step95147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95148⟩, True.intro⟩, step95149⟩, True.intro⟩, step95150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95151 : Forces 17 181 16 [1,3,0,0,0,12,10,0,14,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step95152 : Forces 17 181 16 [1,3,15,0,0,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step119939 : Forces 17 181 17 [1,3,0,15,0,12,10,0,14,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step119940 : Forces 17 181 17 [1,3,16,15,0,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step150271 : Forces 17 181 18 [1,3,0,15,16,12,10,0,14,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step150272 : Forces 17 181 18 [1,3,17,15,16,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step150273 : Forces 17 181 18 [1,3,0,15,16,12,10,17,14,7,0,9,0,5,6,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step150274 : Forces 17 181 18 [1,3,0,15,16,12,10,0,14,7,17,9,0,5,6,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step150275 : Forces 17 181 18 [1,3,0,15,16,12,10,0,14,7,0,9,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step119941 : Forces 17 181 17 [1,3,0,15,16,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150273⟩, True.intro⟩, True.intro⟩, step150274⟩, True.intro⟩, step150275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119942 : Forces 17 181 17 [1,3,0,15,0,12,10,16,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 9997 [(185,p 0x10a0d621416a1cb48c5a062ce2d662a41483c718838c2),(1111,p 0x2139ac3262d42d691e314824418820c2),(556,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step119943 : Forces 17 181 17 [1,3,0,15,0,12,10,0,14,7,16,9,0,5,6,2] [] Required := by
  refine priced 10004 [(365,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(52,p 0x42835839ab2a520e25061e39482c518828c2),(416,p 0x213dac2a4a0e21061e314824418820c2),(521,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step119944 : Forces 17 181 17 [1,3,0,15,0,12,10,0,14,7,0,9,16,5,6,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step95153 : Forces 17 181 16 [1,3,0,15,0,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119940⟩, True.intro⟩, step119941⟩, True.intro⟩, True.intro⟩, step119942⟩, True.intro⟩, True.intro⟩, step119943⟩, True.intro⟩, step119944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119945 : Forces 17 181 17 [1,3,0,0,15,12,10,0,14,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step119946 : Forces 17 181 17 [1,3,16,0,15,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step150276 : Forces 17 181 18 [1,3,0,16,15,12,10,0,14,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step150277 : Forces 17 181 18 [1,3,17,16,15,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step150278 : Forces 17 181 18 [1,3,0,16,15,12,10,17,14,7,0,9,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step150279 : Forces 17 181 18 [1,3,0,16,15,12,10,0,14,7,17,9,0,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x8506b0835641aa1cd499310716830a41442083c718838c2)] ?_
  decide +kernel

theorem step150280 : Forces 17 181 18 [1,3,0,16,15,12,10,0,14,7,0,9,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119947 : Forces 17 181 17 [1,3,0,16,15,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150278⟩, True.intro⟩, True.intro⟩, step150279⟩, True.intro⟩, step150280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119948 : Forces 17 181 17 [1,3,0,0,15,12,10,16,14,7,0,9,0,5,6,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step119949 : Forces 17 181 17 [1,3,0,0,15,12,10,0,14,7,16,9,0,5,6,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step119950 : Forces 17 181 17 [1,3,0,0,15,12,10,0,14,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step95154 : Forces 17 181 16 [1,3,0,0,15,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119946⟩, step119947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119948⟩, True.intro⟩, True.intro⟩, step119949⟩, True.intro⟩, step119950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95155 : Forces 17 181 16 [1,3,0,0,0,12,10,15,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step95156 : Forces 17 181 16 [1,3,0,0,0,12,10,0,14,7,15,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95157 : Forces 17 181 16 [1,3,0,0,0,12,10,0,14,7,0,9,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step75759 : Forces 17 181 15 [1,3,0,0,0,12,10,0,14,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95152⟩, step95153⟩, step95154⟩, True.intro⟩, True.intro⟩, step95155⟩, True.intro⟩, True.intro⟩, step95156⟩, True.intro⟩, step95157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75760 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,7,14,9,0,5,6,2] [] Required := by
  refine priced 10007 [(276,p 0x42835841ab20d51d64c41c5a0c5513c718838c2),(204,p 0x42835841ab20d51964b41c520c4513c718838c2),(120,p 0x2141ac1ad59754941c420c3cd24418820c2),(695,p 0xd6b4aa2420e2c91c318818c2),(72,p 0x84202108)] ?_
  decide +kernel

theorem step75761 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,7,0,9,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step58613 : Forces 17 181 14 [1,3,0,0,0,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step75754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75755⟩, step75756⟩, step75757⟩, True.intro⟩, True.intro⟩, step75758⟩, step75759⟩, True.intro⟩, step75760⟩, True.intro⟩, step75761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35257 : Forces 17 181 13 [1,3,0,0,0,12,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58613
  decide +kernel

end Pure17L181
