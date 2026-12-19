import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90826 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90827 : Forces 17 181 15 [1,3,14,0,0,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step114624 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114625 : Forces 17 181 16 [1,3,15,14,0,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step114626 : Forces 17 181 16 [1,3,0,14,15,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10006 [(426,p 0x2141ac4282d46592d0714830941442083c718838c2),(212,p 0x10a0d61d316a32b948389418420a34618830c2),(107,p 0x10a0d61d316a32a948389418420a34518828c2),(532,p 0x264210)] ?_
  decide +kernel

theorem step114627 : Forces 17 181 16 [1,3,0,14,0,9,12,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x2141ac4272d464c4a0524e292622414834618830c2),(667,p 0x10a0d619316a2e525025271e314824418820c2),(2000,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step145433 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145434 : Forces 17 181 17 [1,3,16,14,0,9,12,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step145435 : Forces 17 181 17 [1,3,0,14,16,9,12,0,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step145436 : Forces 17 181 17 [1,3,0,14,0,9,12,16,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145437 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,10,16,8,0,6,5,2] [] Required := by
  refine priced 10003 [(455,p 0x8506b0835639aa32520e290622394834618830c2),(454,p 0x2141ac2a4a0e21061e314824418820c2),(1818,p 0x10840529418c6)] ?_
  decide +kernel

theorem step145438 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,10,0,8,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step114628 : Forces 17 181 16 [1,3,0,14,0,9,12,0,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145434⟩, True.intro⟩, step145435⟩, True.intro⟩, True.intro⟩, step145436⟩, True.intro⟩, True.intro⟩, step145437⟩, True.intro⟩, step145438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114629 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,10,15,8,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8cb2520e290622394834618830c2),(357,p 0x4c8420294a1c318818c2),(358,p 0x990840529418c6)] ?_
  decide +kernel

theorem step114630 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90828 : Forces 17 181 15 [1,3,0,14,0,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114625⟩, True.intro⟩, step114626⟩, True.intro⟩, True.intro⟩, step114627⟩, step114628⟩, True.intro⟩, step114629⟩, True.intro⟩, step114630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114631 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step114632 : Forces 17 181 16 [1,3,15,0,14,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step114633 : Forces 17 181 16 [1,3,0,15,14,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10006 [(426,p 0x2141ac4282d46592d0714830941442083c718838c2),(212,p 0x10a0d61d316a32b948389418420a34618830c2),(107,p 0x10a0d61d316a32a948389418420a34518828c2),(532,p 0x264210)] ?_
  decide +kernel

theorem step145439 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145440 : Forces 17 181 17 [1,3,16,0,14,9,12,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145441 : Forces 17 181 17 [1,3,0,16,14,9,12,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step167835 : Forces 17 181 18 [1,3,0,0,14,9,12,15,16,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step167836 : Forces 17 181 18 [1,3,17,0,14,9,12,15,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167837 : Forces 17 181 18 [1,3,0,17,14,9,12,15,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step167838 : Forces 17 181 18 [1,3,0,0,14,9,12,15,16,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step167839 : Forces 17 181 18 [1,3,0,0,14,9,12,15,16,10,0,8,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step145442 : Forces 17 181 17 [1,3,0,0,14,9,12,15,16,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167836⟩, step167837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167838⟩, True.intro⟩, step167839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145443 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,10,16,8,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x10a0d6106ac835464c4a05a4e29261292913c718838c2),(392,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(588,p 0x35ad1494891c318818c2),(589,p 0x25291218c6)] ?_
  decide +kernel

theorem step145444 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114634 : Forces 17 181 16 [1,3,0,0,14,9,12,15,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145440⟩, step145441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145442⟩, True.intro⟩, step145443⟩, True.intro⟩, step145444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145445 : Forces 17 181 17 [1,3,0,0,14,9,12,0,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145446 : Forces 17 181 17 [1,3,16,0,14,9,12,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step145447 : Forces 17 181 17 [1,3,0,16,14,9,12,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(385,p 0x10a0d621396a18b499290714830941442083c618830c2),(384,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(385,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step167840 : Forces 17 181 18 [1,3,0,0,14,9,12,16,15,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step167841 : Forces 17 181 18 [1,3,17,0,14,9,12,16,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167842 : Forces 17 181 18 [1,3,0,17,14,9,12,16,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step167843 : Forces 17 181 18 [1,3,0,0,14,9,12,16,15,10,17,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167844 : Forces 17 181 18 [1,3,0,0,14,9,12,16,15,10,0,8,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step145448 : Forces 17 181 17 [1,3,0,0,14,9,12,16,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167841⟩, step167842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167843⟩, True.intro⟩, step167844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145449 : Forces 17 181 17 [1,3,0,0,14,9,12,0,15,10,16,8,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x10a0d6106ac835435a932620e29061482913c718838c2),(555,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step145450 : Forces 17 181 17 [1,3,0,0,14,9,12,0,15,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step114635 : Forces 17 181 16 [1,3,0,0,14,9,12,0,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145446⟩, step145447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145448⟩, True.intro⟩, True.intro⟩, step145449⟩, True.intro⟩, step145450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114636 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step114637 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90829 : Forces 17 181 15 [1,3,0,0,14,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114632⟩, step114633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114634⟩, step114635⟩, True.intro⟩, step114636⟩, True.intro⟩, step114637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114638 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114639 : Forces 17 181 16 [1,3,15,0,0,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145451 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145452 : Forces 17 181 17 [1,3,16,15,0,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step167845 : Forces 17 181 18 [1,3,0,15,16,9,12,14,0,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step167846 : Forces 17 181 18 [1,3,17,15,16,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step167847 : Forces 17 181 18 [1,3,0,15,16,9,12,14,17,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step167848 : Forces 17 181 18 [1,3,0,15,16,9,12,14,0,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167849 : Forces 17 181 18 [1,3,0,15,16,9,12,14,0,10,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 11 14 31 ?_
  decide +kernel

theorem step145453 : Forces 17 181 17 [1,3,0,15,16,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167847⟩, True.intro⟩, step167848⟩, True.intro⟩, step167849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145454 : Forces 17 181 17 [1,3,0,15,0,9,12,14,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step145455 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step145456 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114640 : Forces 17 181 16 [1,3,0,15,0,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145452⟩, True.intro⟩, step145453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145454⟩, True.intro⟩, step145455⟩, True.intro⟩, step145456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145457 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145458 : Forces 17 181 17 [1,3,16,0,15,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145459 : Forces 17 181 17 [1,3,0,16,15,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10004 [(541,p 0x8506b109cb519312814938a4984a4a3c618830c2),(270,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(540,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step145460 : Forces 17 181 17 [1,3,0,0,15,9,12,14,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step145461 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145462 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114641 : Forces 17 181 16 [1,3,0,0,15,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145458⟩, step145459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145460⟩, True.intro⟩, step145461⟩, True.intro⟩, step145462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145463 : Forces 17 181 17 [1,3,0,0,0,9,12,14,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145464 : Forces 17 181 17 [1,3,16,0,0,9,12,14,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145465 : Forces 17 181 17 [1,3,0,16,0,9,12,14,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145466 : Forces 17 181 17 [1,3,0,0,16,9,12,14,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step145467 : Forces 17 181 17 [1,3,0,0,0,9,12,14,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step145468 : Forces 17 181 17 [1,3,0,0,0,9,12,14,15,10,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114642 : Forces 17 181 16 [1,3,0,0,0,9,12,14,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145464⟩, step145465⟩, step145466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145467⟩, True.intro⟩, step145468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145469 : Forces 17 181 17 [1,3,0,0,0,9,12,14,0,10,15,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step145470 : Forces 17 181 17 [1,3,16,0,0,9,12,14,0,10,15,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step167850 : Forces 17 181 18 [1,3,0,16,0,9,12,14,0,10,15,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step167851 : Forces 17 181 18 [1,3,17,16,0,9,12,14,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 33 ?_
  decide +kernel

theorem step167852 : Forces 17 181 18 [1,3,0,16,17,9,12,14,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 33 ?_
  decide +kernel

theorem step167853 : Forces 17 181 18 [1,3,0,16,0,9,12,14,17,10,15,8,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x8506b0835641aa26414834618830c2),(1,p 0x529418c6)] ?_
  decide +kernel

theorem step167854 : Forces 17 181 18 [1,3,0,16,0,9,12,14,0,10,15,8,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145471 : Forces 17 181 17 [1,3,0,16,0,9,12,14,0,10,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167851⟩, True.intro⟩, step167852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145472 : Forces 17 181 17 [1,3,0,0,16,9,12,14,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step145473 : Forces 17 181 17 [1,3,0,0,0,9,12,14,16,10,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step145474 : Forces 17 181 17 [1,3,0,0,0,9,12,14,0,10,15,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114643 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,10,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145470⟩, step145471⟩, step145472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114644 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90830 : Forces 17 181 15 [1,3,0,0,0,9,12,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114639⟩, step114640⟩, step114641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114642⟩, True.intro⟩, step114643⟩, True.intro⟩, step114644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114645 : Forces 17 181 16 [1,3,0,0,0,9,12,0,14,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114646 : Forces 17 181 16 [1,3,15,0,0,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step145475 : Forces 17 181 17 [1,3,0,15,0,9,12,0,14,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145476 : Forces 17 181 17 [1,3,16,15,0,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step167855 : Forces 17 181 18 [1,3,0,15,16,9,12,0,14,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step167856 : Forces 17 181 18 [1,3,17,15,16,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167857 : Forces 17 181 18 [1,3,0,15,16,9,12,17,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step167858 : Forces 17 181 18 [1,3,0,15,16,9,12,0,14,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167859 : Forces 17 181 18 [1,3,0,15,16,9,12,0,14,10,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 11 14 31 ?_
  decide +kernel

theorem step145477 : Forces 17 181 17 [1,3,0,15,16,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167857⟩, True.intro⟩, True.intro⟩, step167858⟩, True.intro⟩, step167859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145478 : Forces 17 181 17 [1,3,0,15,0,9,12,16,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145479 : Forces 17 181 17 [1,3,0,15,0,9,12,0,14,10,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145480 : Forces 17 181 17 [1,3,0,15,0,9,12,0,14,10,0,8,16,6,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step114647 : Forces 17 181 16 [1,3,0,15,0,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145476⟩, True.intro⟩, step145477⟩, True.intro⟩, True.intro⟩, step145478⟩, True.intro⟩, True.intro⟩, step145479⟩, True.intro⟩, step145480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114648 : Forces 17 181 16 [1,3,0,0,15,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step145481 : Forces 17 181 17 [1,3,0,0,0,9,12,15,14,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145482 : Forces 17 181 17 [1,3,16,0,0,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145483 : Forces 17 181 17 [1,3,0,16,0,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step167860 : Forces 17 181 18 [1,3,0,0,16,9,12,15,14,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step167861 : Forces 17 181 18 [1,3,17,0,16,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step176047 : Forces 17 181 19 [1,3,0,17,16,9,12,15,14,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176048 : Forces 17 181 19 [1,3,18,17,16,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step176049 : Forces 17 181 19 [1,3,0,17,16,9,12,15,14,10,18,8,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step176050 : Forces 17 181 19 [1,3,0,17,16,9,12,15,14,10,0,8,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step167862 : Forces 17 181 18 [1,3,0,17,16,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176049⟩, True.intro⟩, step176050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167863 : Forces 17 181 18 [1,3,0,0,16,9,12,15,14,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167864 : Forces 17 181 18 [1,3,0,0,16,9,12,15,14,10,0,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step145484 : Forces 17 181 17 [1,3,0,0,16,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167861⟩, step167862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167863⟩, True.intro⟩, step167864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145485 : Forces 17 181 17 [1,3,0,0,0,9,12,15,14,10,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145486 : Forces 17 181 17 [1,3,0,0,0,9,12,15,14,10,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114649 : Forces 17 181 16 [1,3,0,0,0,9,12,15,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145482⟩, step145483⟩, step145484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145485⟩, True.intro⟩, step145486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114650 : Forces 17 181 16 [1,3,0,0,0,9,12,0,14,10,15,8,0,6,5,2] [] Required := by
  refine priced 10001 [(278,p 0x2141ac20d5906a86b5264b41c520c4d13c618830c2),(555,p 0x8506b06b5654941c420c3cd24418820c2),(278,p 0xd6b442103491c318818c2),(2222,p 0x842059218c6)] ?_
  decide +kernel

theorem step114651 : Forces 17 181 16 [1,3,0,0,0,9,12,0,14,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90831 : Forces 17 181 15 [1,3,0,0,0,9,12,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114646⟩, step114647⟩, step114648⟩, True.intro⟩, True.intro⟩, step114649⟩, True.intro⟩, True.intro⟩, step114650⟩, True.intro⟩, step114651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90832 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 10001 [(625,p 0x42835841ab20d51964b41c520c44f34618830c2),(313,p 0x2642102c91c318818c2),(1562,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step90833 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71732 : Forces 17 181 14 [1,3,0,0,0,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90827⟩, step90828⟩, step90829⟩, True.intro⟩, True.intro⟩, step90830⟩, step90831⟩, True.intro⟩, step90832⟩, True.intro⟩, step90833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53787 : Forces 17 181 13 [1,3,0,0,0,9,12,0,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71732
  decide +kernel

theorem step90834 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90835 : Forces 17 181 15 [1,3,14,0,0,9,0,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step90836 : Forces 17 181 15 [1,3,0,14,0,9,0,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x42835884e5a8c98941528e622414834618830c2),(196,p 0x42835884d5a8c98941528e622394834618830c2),(588,p 0x42835864c5a8b94941320e61e314824418820c2),(1765,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step90837 : Forces 17 181 15 [1,3,0,0,14,9,0,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(543,p 0x42835884e5a8c98941528e612729134618830c2),(109,p 0x42835884e5a8c98941528e612728f34618830c2),(109,p 0x42835864c5a8b94941320e60e728d24418820c2),(326,p 0x5ad625290e73891c318818c2),(543,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step114652 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114653 : Forces 17 181 16 [1,3,15,0,0,9,14,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step114654 : Forces 17 181 16 [1,3,0,15,0,9,14,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x2141ac4272d464c4a0524e292622414834618830c2),(667,p 0x10a0d619316a2e525025271e314824418820c2),(2000,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step145487 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145488 : Forces 17 181 17 [1,3,16,0,15,9,14,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145489 : Forces 17 181 17 [1,3,0,16,15,9,14,12,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x8506b109cb519312814938a4984a4a34618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step145490 : Forces 17 181 17 [1,3,0,0,15,9,14,12,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step145491 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145492 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114655 : Forces 17 181 16 [1,3,0,0,15,9,14,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145488⟩, step145489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145490⟩, True.intro⟩, step145491⟩, True.intro⟩, step145492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145493 : Forces 17 181 17 [1,3,0,0,0,9,14,12,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145494 : Forces 17 181 17 [1,3,16,0,0,9,14,12,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145495 : Forces 17 181 17 [1,3,0,16,0,9,14,12,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145496 : Forces 17 181 17 [1,3,0,0,16,9,14,12,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step145497 : Forces 17 181 17 [1,3,0,0,0,9,14,12,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step145498 : Forces 17 181 17 [1,3,0,0,0,9,14,12,15,10,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step114656 : Forces 17 181 16 [1,3,0,0,0,9,14,12,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145494⟩, step145495⟩, step145496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145497⟩, True.intro⟩, step145498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114657 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114658 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90838 : Forces 17 181 15 [1,3,0,0,0,9,14,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114653⟩, step114654⟩, step114655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114656⟩, True.intro⟩, step114657⟩, True.intro⟩, step114658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114659 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step114660 : Forces 17 181 16 [1,3,15,0,0,9,0,12,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step114661 : Forces 17 181 16 [1,3,0,15,0,9,0,12,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2141ac426ad4316918b41528e622394834618830c2),(476,p 0x10a0d619316a16b49320e61e314824418820c2),(1429,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step114662 : Forces 17 181 16 [1,3,0,0,15,9,0,12,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step114663 : Forces 17 181 16 [1,3,0,0,0,9,15,12,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114664 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,10,15,8,0,6,5,2] [] Required := by
  refine priced 9998 [(182,p 0x8506b0835639aa2e51cc4cf34618830c2),(363,p 0x8506b0835639aa2e51cc44f34618830c2),(182,p 0x8506b0835635aa2e51cc44f34618830c2),(364,p 0x39ce2c91c318818c2),(182,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step114665 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,10,0,8,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90839 : Forces 17 181 15 [1,3,0,0,0,9,0,12,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114660⟩, step114661⟩, step114662⟩, True.intro⟩, step114663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114664⟩, True.intro⟩, step114665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90840 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 10005 [(580,p 0x42835841ab1ed51931282e51cc4d134618830c2),(145,p 0x2141ac1ad59729282641cc3cd24418820c2),(579,p 0x94a439ce2c91c318818c2),(435,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step90841 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71733 : Forces 17 181 14 [1,3,0,0,0,9,0,12,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90835⟩, step90836⟩, step90837⟩, True.intro⟩, step90838⟩, True.intro⟩, step90839⟩, True.intro⟩, step90840⟩, True.intro⟩, step90841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53788 : Forces 17 181 13 [1,3,0,0,0,9,0,12,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71733
  decide +kernel

end Pure17L181
