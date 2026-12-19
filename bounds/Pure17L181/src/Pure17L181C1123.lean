import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90842 : Forces 17 181 15 [1,3,0,0,0,9,0,0,12,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step90843 : Forces 17 181 15 [1,3,14,0,0,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step90844 : Forces 17 181 15 [1,3,0,14,0,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x42835884d5a862d265528e626394834618830c2),(1,p 0x42835884d5a862d265528e622394834618830c2),(1,p 0x42835864c5a862d255320e61e31482c418820c2),(1,p 0x42835864c5a862d255320e61e314824418820c2),(1,p 0x42835864c5a85ad255320e61e314824418820c2),(7,p 0xb5ac88e738529418c6)] ?_
  decide +kernel

theorem step114666 : Forces 17 181 16 [1,3,0,0,14,9,0,0,12,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step114667 : Forces 17 181 16 [1,3,15,0,14,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step114668 : Forces 17 181 16 [1,3,0,15,14,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(484,p 0x2141ac4272d4316932a94730839439c834618830c2),(322,p 0x2141ac3a62d431692ea92730839439c834618830c2),(323,p 0x5ad644739c18c6)] ?_
  decide +kernel

theorem step145499 : Forces 17 181 17 [1,3,0,0,14,9,15,0,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145500 : Forces 17 181 17 [1,3,16,0,14,9,15,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step145501 : Forces 17 181 17 [1,3,0,16,14,9,15,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x8506b109ab50c5a4c94838a4184a0a34618830c2),(278,p 0x8506b109ab50c5a4b94838a418420a34618830c2),(277,p 0x8506b0e98b50c5a4b948389418420a34518828c2),(556,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145502 : Forces 17 181 17 [1,3,0,0,14,9,15,16,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145503 : Forces 17 181 17 [1,3,0,0,14,9,15,0,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145504 : Forces 17 181 17 [1,3,0,0,14,9,15,0,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step114669 : Forces 17 181 16 [1,3,0,0,14,9,15,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145500⟩, step145501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145502⟩, True.intro⟩, True.intro⟩, step145503⟩, True.intro⟩, step145504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114670 : Forces 17 181 16 [1,3,0,0,14,9,0,15,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac4272d4316918b41528e612728f34618830c2),(715,p 0x1ce71218c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step114671 : Forces 17 181 16 [1,3,0,0,14,9,0,0,12,10,15,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step114672 : Forces 17 181 16 [1,3,0,0,14,9,0,0,12,10,0,8,15,6,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step90845 : Forces 17 181 15 [1,3,0,0,14,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114667⟩, step114668⟩, True.intro⟩, True.intro⟩, step114669⟩, step114670⟩, True.intro⟩, True.intro⟩, step114671⟩, True.intro⟩, step114672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114673 : Forces 17 181 16 [1,3,0,0,0,9,14,0,12,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114674 : Forces 17 181 16 [1,3,15,0,0,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step145505 : Forces 17 181 17 [1,3,0,15,0,9,14,0,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145506 : Forces 17 181 17 [1,3,16,15,0,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step167865 : Forces 17 181 18 [1,3,0,15,16,9,14,0,12,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step167866 : Forces 17 181 18 [1,3,17,15,16,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d254941c420c),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step167867 : Forces 17 181 18 [1,3,0,15,16,9,14,17,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step167868 : Forces 17 181 18 [1,3,0,15,16,9,14,0,12,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167869 : Forces 17 181 18 [1,3,0,15,16,9,14,0,12,10,0,8,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step145507 : Forces 17 181 17 [1,3,0,15,16,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167867⟩, True.intro⟩, True.intro⟩, step167868⟩, True.intro⟩, step167869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145508 : Forces 17 181 17 [1,3,0,15,0,9,14,16,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145509 : Forces 17 181 17 [1,3,0,15,0,9,14,0,12,10,16,8,0,6,5,2] [] Required := by
  refine priced 10003 [(455,p 0x8506b0835639aa32520e290622394834618830c2),(454,p 0x2141ac2a4a0e21061e314824418820c2),(1818,p 0x10840529418c6)] ?_
  decide +kernel

theorem step145510 : Forces 17 181 17 [1,3,0,15,0,9,14,0,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step114675 : Forces 17 181 16 [1,3,0,15,0,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145506⟩, True.intro⟩, step145507⟩, True.intro⟩, True.intro⟩, step145508⟩, True.intro⟩, True.intro⟩, step145509⟩, True.intro⟩, step145510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145511 : Forces 17 181 17 [1,3,0,0,15,9,14,0,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145512 : Forces 17 181 17 [1,3,16,0,15,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step167870 : Forces 17 181 18 [1,3,0,16,15,9,14,0,12,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step176051 : Forces 17 181 19 [1,3,17,16,15,9,14,0,12,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a),(4,p 0x8506b109ab50c5a4b96838a418420a),(12,p 0x8506b0e9ab50c5a4b948389418420a),(8,p 0x426b5864c5a85ad254941c420c),(4,p 0x1ad6992d6a22420e),(2,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step176052 : Forces 17 181 19 [1,3,17,16,15,9,14,18,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step176053 : Forces 17 181 19 [1,3,17,16,15,9,14,0,12,10,18,8,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step176054 : Forces 17 181 19 [1,3,17,16,15,9,14,0,12,10,0,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167871 : Forces 17 181 18 [1,3,17,16,15,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176052⟩, True.intro⟩, True.intro⟩, step176053⟩, True.intro⟩, step176054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167872 : Forces 17 181 18 [1,3,0,16,15,9,14,17,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step167873 : Forces 17 181 18 [1,3,0,16,15,9,14,0,12,10,17,8,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8c94838a418420a34618830c2),(1429,p 0x842018c6)] ?_
  decide +kernel

theorem step167874 : Forces 17 181 18 [1,3,0,16,15,9,14,0,12,10,0,8,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step145513 : Forces 17 181 17 [1,3,0,16,15,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167872⟩, True.intro⟩, True.intro⟩, step167873⟩, True.intro⟩, step167874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145514 : Forces 17 181 17 [1,3,0,0,15,9,14,16,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145515 : Forces 17 181 17 [1,3,0,0,15,9,14,0,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145516 : Forces 17 181 17 [1,3,0,0,15,9,14,0,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step114676 : Forces 17 181 16 [1,3,0,0,15,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145512⟩, step145513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145514⟩, True.intro⟩, True.intro⟩, step145515⟩, True.intro⟩, step145516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145517 : Forces 17 181 17 [1,3,0,0,0,9,14,15,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145518 : Forces 17 181 17 [1,3,16,0,0,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145519 : Forces 17 181 17 [1,3,0,16,0,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step167875 : Forces 17 181 18 [1,3,0,0,16,9,14,15,12,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176055 : Forces 17 181 19 [1,3,17,0,16,9,14,15,12,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176056 : Forces 17 181 19 [1,3,17,18,16,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 51 ?_
  decide +kernel

theorem step177541 : Forces 17 181 20 [1,3,17,0,16,9,14,15,12,10,18,8,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177542 : Forces 17 181 20 [1,3,17,19,16,9,14,15,12,10,18,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 36 ?_
  decide +kernel

theorem step177543 : Forces 17 181 20 [1,3,17,0,16,9,14,15,12,10,18,8,19,6,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step176057 : Forces 17 181 19 [1,3,17,0,16,9,14,15,12,10,18,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step177541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176058 : Forces 17 181 19 [1,3,17,0,16,9,14,15,12,10,0,8,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step167876 : Forces 17 181 18 [1,3,17,0,16,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176057⟩, True.intro⟩, step176058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176059 : Forces 17 181 19 [1,3,0,17,16,9,14,15,12,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176060 : Forces 17 181 19 [1,3,18,17,16,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step177544 : Forces 17 181 20 [1,3,0,17,16,9,14,15,12,10,18,8,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177545 : Forces 17 181 20 [1,3,19,17,16,9,14,15,12,10,18,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 36 ?_
  decide +kernel

theorem step177546 : Forces 17 181 20 [1,3,0,17,16,9,14,15,12,10,18,8,19,6,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step176061 : Forces 17 181 19 [1,3,0,17,16,9,14,15,12,10,18,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step177544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176062 : Forces 17 181 19 [1,3,0,17,16,9,14,15,12,10,0,8,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step167877 : Forces 17 181 18 [1,3,0,17,16,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176061⟩, True.intro⟩, step176062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167878 : Forces 17 181 18 [1,3,0,0,16,9,14,15,12,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167879 : Forces 17 181 18 [1,3,0,0,16,9,14,15,12,10,0,8,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step145520 : Forces 17 181 17 [1,3,0,0,16,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167876⟩, step167877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167878⟩, True.intro⟩, step167879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145521 : Forces 17 181 17 [1,3,0,0,0,9,14,15,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step145522 : Forces 17 181 17 [1,3,0,0,0,9,14,15,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step114677 : Forces 17 181 16 [1,3,0,0,0,9,14,15,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145518⟩, step145519⟩, step145520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145521⟩, True.intro⟩, step145522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114678 : Forces 17 181 16 [1,3,0,0,0,9,14,0,12,10,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114679 : Forces 17 181 16 [1,3,0,0,0,9,14,0,12,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step90846 : Forces 17 181 15 [1,3,0,0,0,9,14,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114674⟩, step114675⟩, step114676⟩, True.intro⟩, True.intro⟩, step114677⟩, True.intro⟩, True.intro⟩, step114678⟩, True.intro⟩, step114679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114680 : Forces 17 181 16 [1,3,0,0,0,9,0,14,12,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step114681 : Forces 17 181 16 [1,3,15,0,0,9,0,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step114682 : Forces 17 181 16 [1,3,0,15,0,9,0,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2141ac426ad4316918b41528e622394834618830c2),(476,p 0x10a0d619316a16b49320e61e314824418820c2),(1429,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step145523 : Forces 17 181 17 [1,3,0,0,15,9,0,14,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step145524 : Forces 17 181 17 [1,3,16,0,15,9,0,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x8506b0c98b50c5a4990730739468841842082102),(2,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step145525 : Forces 17 181 17 [1,3,0,16,15,9,0,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d621356a18b48c5a0a94730839439c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step167880 : Forces 17 181 18 [1,3,0,0,15,9,16,14,12,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176063 : Forces 17 181 19 [1,3,17,0,15,9,16,14,12,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176064 : Forces 17 181 19 [1,3,17,18,15,9,16,14,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step176065 : Forces 17 181 19 [1,3,17,0,15,9,16,14,12,10,18,8,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step176066 : Forces 17 181 19 [1,3,17,0,15,9,16,14,12,10,0,8,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step167881 : Forces 17 181 18 [1,3,17,0,15,9,16,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176065⟩, True.intro⟩, step176066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167882 : Forces 17 181 18 [1,3,0,17,15,9,16,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x8506b109cb50c5a462d034618830c2)] ?_
  decide +kernel

theorem step167883 : Forces 17 181 18 [1,3,0,0,15,9,16,14,12,10,17,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167884 : Forces 17 181 18 [1,3,0,0,15,9,16,14,12,10,0,8,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step145526 : Forces 17 181 17 [1,3,0,0,15,9,16,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167881⟩, step167882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167883⟩, True.intro⟩, step167884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145527 : Forces 17 181 17 [1,3,0,0,15,9,0,14,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145528 : Forces 17 181 17 [1,3,0,0,15,9,0,14,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step114683 : Forces 17 181 16 [1,3,0,0,15,9,0,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145524⟩, step145525⟩, True.intro⟩, True.intro⟩, step145526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145527⟩, True.intro⟩, step145528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145529 : Forces 17 181 17 [1,3,0,0,0,9,15,14,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145530 : Forces 17 181 17 [1,3,16,0,0,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145531 : Forces 17 181 17 [1,3,0,16,0,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step167885 : Forces 17 181 18 [1,3,0,0,16,9,15,14,12,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176067 : Forces 17 181 19 [1,3,17,0,16,9,15,14,12,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176068 : Forces 17 181 19 [1,3,17,18,16,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 51 ?_
  decide +kernel

theorem step176069 : Forces 17 181 19 [1,3,17,0,16,9,15,14,12,10,18,8,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step176070 : Forces 17 181 19 [1,3,17,0,16,9,15,14,12,10,0,8,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step167886 : Forces 17 181 18 [1,3,17,0,16,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176069⟩, True.intro⟩, step176070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167887 : Forces 17 181 18 [1,3,0,17,16,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x8506b109cb50c5a462d034618830c2),(667,p 0x42835864c5a85ad224418820c2),(2000,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step167888 : Forces 17 181 18 [1,3,0,0,16,9,15,14,12,10,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167889 : Forces 17 181 18 [1,3,0,0,16,9,15,14,12,10,0,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 38 ?_
  decide +kernel

theorem step145532 : Forces 17 181 17 [1,3,0,0,16,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167886⟩, step167887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167888⟩, True.intro⟩, step167889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145533 : Forces 17 181 17 [1,3,0,0,0,9,15,14,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145534 : Forces 17 181 17 [1,3,0,0,0,9,15,14,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step114684 : Forces 17 181 16 [1,3,0,0,0,9,15,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145530⟩, step145531⟩, step145532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145533⟩, True.intro⟩, step145534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114685 : Forces 17 181 16 [1,3,0,0,0,9,0,14,12,10,15,8,0,6,5,2] [] Required := by
  refine priced 9998 [(182,p 0x8506b0835639aa2e51cc4cf34618830c2),(363,p 0x8506b0835639aa2e51cc44f34618830c2),(182,p 0x8506b0835635aa2e51cc44f34618830c2),(364,p 0x39ce2c91c318818c2),(182,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step114686 : Forces 17 181 16 [1,3,0,0,0,9,0,14,12,10,0,8,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90847 : Forces 17 181 15 [1,3,0,0,0,9,0,14,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114681⟩, step114682⟩, step114683⟩, True.intro⟩, step114684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114685⟩, True.intro⟩, step114686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90848 : Forces 17 181 15 [1,3,0,0,0,9,0,0,12,10,14,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step90849 : Forces 17 181 15 [1,3,0,0,0,9,0,0,12,10,0,8,14,6,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step71734 : Forces 17 181 14 [1,3,0,0,0,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90843⟩, step90844⟩, step90845⟩, True.intro⟩, step90846⟩, step90847⟩, True.intro⟩, True.intro⟩, step90848⟩, True.intro⟩, step90849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53789 : Forces 17 181 13 [1,3,0,0,0,9,0,0,12,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71734
  decide +kernel

theorem step53790 : Forces 17 181 13 [1,3,0,0,0,9,0,0,0,10,12,8,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc45134618830c2),(666,p 0x2a89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step53791 : Forces 17 181 13 [1,3,0,0,0,9,0,0,0,10,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step12071 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,10,8,0,6,5,2] [] Required := by
  refine priced 9998 [(51,p 0x10a0d6106ad0b2cae51cc4d134618830c2),(153,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(102,p 0x10a0d6106acdb2cae51cc4cf34618830c2),(153,p 0x10a0d6106acdb2cae51cc44f34618830c2),(230,p 0x10a0d6106acdb2bae51cc44f34618830c2),(25,p 0x10a0d6106acdb2baa49cc44f34518828c2),(408,p 0xd6b4aa689e39cc2c91c318818c2),(256,p 0x154d11ce71218c6),(51,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step12072 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,0,8,10,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db2cae51cc4cf34618830c2),(4,p 0x42db2bae51cc44f34618830c2),(12,p 0x3adb2baa49cc44f34518828c2),(8,p 0x32caeaa641cc3cb24418820c2),(4,p 0x32baa8a239cc3491c318818c2),(2,p 0xbaa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step12073 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,0,8,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db2c9683954cf34618830c2),(4,p 0x2141ac42db2b96839544f34618830c2),(12,p 0x2141ac3adb2b94839344f34518828c2),(8,p 0x2135ac32caea9283913cb24418820c2),(4,p 0x35ad32baa890838f3491c318818c2),(2,p 0xd6b4baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step12074 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step12075 : Forces 17 181 11 [1,3,0,10,0,0,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(718,p 0x10a0d61d6595ca41c9a239482c518828c2),(143,p 0x10a0d61d65954a41c89e39482c518828c2),(144,p 0x10a0d61b65754941c89e39482c518828c2),(48,p 0x1cd6995d54c841c79a294824418820c2),(95,p 0x2eaa6421034529418c6),(574,p 0xbaa990840631818c6),(144,p 0xb94a508420318c),(574,p 0x5ca528318c)] ?_
  decide +kernel

theorem step12076 : Forces 17 181 11 [1,3,0,0,10,0,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10005 [(115,p 0x10a0d62185b64c41ca9262913c718838c2),(345,p 0x10a0d61d6595ca41c990628f2c518828c2),(460,p 0x10a0d61d65954a41c890628f2c518828c2),(1034,p 0xbaa990840631818c6),(115,p 0xa528318c)] ?_
  decide +kernel

theorem step53792 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,0,0,8,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d6216d964b41c520c4cf34618830c2),(4,p 0x10a0d6216d95cb41c520c44f34618830c2),(12,p 0x10a0d61d6d95ca41c4a0c44f34518828c2),(8,p 0x109ad61965754941c420c3cb24418820c2),(4,p 0xd6b4caeaa2420e3491c318818c2),(2,p 0x35ad2eaa642102c91c318818c2)] ?_
  decide +kernel

theorem step53793 : Forces 17 181 13 [1,3,12,0,0,10,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6975532108162108)] ?_
  decide +kernel

theorem step53794 : Forces 17 181 13 [1,3,0,12,0,10,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x8506b10b6cae520e290622394834618830c2),(476,p 0x8506b0cb2baa4a0e21061e314824418820c2),(1429,p 0xbaa990840529418c6),(476,p 0x2eaa64210)] ?_
  decide +kernel

theorem step53795 : Forces 17 181 13 [1,3,0,0,12,10,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(49,p 0x8506b10c2eb25a0e29061482913c718838c2),(149,p 0x8506b10bacae520e290612829134618830c2),(345,p 0x8506b10b6cae520e290612829134618830c2),(148,p 0x8506b10b6cae520e290612828f34518828c2),(297,p 0x35ad32baa89083891c318818c2),(321,p 0xd6b4baa99084091c318818c2),(98,p 0xaa64210),(445,p 0x2a4a52),(99,p 0x5294)] ?_
  decide +kernel

theorem step53796 : Forces 17 181 13 [1,3,0,0,0,10,9,12,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x8506b10bac98940b49c524c4d134618830c2),(223,p 0x8506b0db2b94940949c4a4c3cd24418820c2),(222,p 0x42835865954a4a04a4e3cd24418820c2),(444,p 0xbaa4a522c91c318818c2),(667,p 0x175494a459218c6)] ?_
  decide +kernel

theorem step53797 : Forces 17 181 13 [1,3,0,0,0,10,9,0,12,0,0,8,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x8506b0eb2629254a41c4a0c44f2c518828c2),(527,p 0x8506b0db2629254941c4a0c3cd24418820c2),(263,p 0x5ca52842102c91c318818c2),(1316,p 0xb94a50842059218c6),(526,p 0x5ca528294a)] ?_
  decide +kernel

theorem step90850 : Forces 17 181 15 [1,3,0,0,0,10,9,0,0,12,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90851 : Forces 17 181 15 [1,3,14,0,0,10,9,0,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step90852 : Forces 17 181 15 [1,3,0,14,0,10,9,0,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x4283588505a8db25a0e29062641483c718838c2),(732,p 0x42835864c5a8baa4a0e21061e314824418820c2),(1951,p 0xb5ac990840529418c6)] ?_
  decide +kernel

theorem step90853 : Forces 17 181 15 [1,3,0,0,14,10,9,0,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 9996 [(256,p 0x4283588505a8db2620e29061482913c718838c2),(513,p 0x42835874c5a8caa520e250610828f2c518828c2),(513,p 0x6b5a316b2a89083891c318818c2)] ?_
  decide +kernel

theorem step114687 : Forces 17 181 16 [1,3,0,0,0,10,9,14,0,12,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114688 : Forces 17 181 16 [1,3,15,0,0,10,9,14,0,12,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step114689 : Forces 17 181 16 [1,3,0,15,0,10,9,14,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x2141ac4272d464c4a0524e292622414834618830c2),(667,p 0x10a0d619316a2e525025271e314824418820c2),(2000,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step114690 : Forces 17 181 16 [1,3,0,0,15,10,9,14,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(244,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(325,p 0x10a0d61d316a325250292712930f2c518828c2),(325,p 0x10a0d61b316a2e5250252712930d24418820c2),(407,p 0x6b5a316b1294891c318818c2),(975,p 0x5ad625291218c6)] ?_
  decide +kernel

theorem step114691 : Forces 17 181 16 [1,3,0,0,0,10,9,14,15,12,0,8,0,6,5,2] [] Required := by
  refine priced 4999 [(294,p 0x4283586cc5a862d23cd24418820c2),(294,p 0x42835864c5a85ad23cd24418820c2),(1471,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step114692 : Forces 17 181 16 [1,3,0,0,0,10,9,14,0,12,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114693 : Forces 17 181 16 [1,3,0,0,0,10,9,14,0,12,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step90854 : Forces 17 181 15 [1,3,0,0,0,10,9,14,0,12,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114688⟩, step114689⟩, step114690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114691⟩, True.intro⟩, step114692⟩, True.intro⟩, step114693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114694 : Forces 17 181 16 [1,3,0,0,0,10,9,0,14,12,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114695 : Forces 17 181 16 [1,3,15,0,0,10,9,0,14,12,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step114696 : Forces 17 181 16 [1,3,0,15,0,10,9,0,14,12,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(556,p 0x2141ac3a62d431692a520e25062239482c518828c2),(555,p 0x2141ac3262d42d692a4a0e21061e314824418820c2),(1667,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step145535 : Forces 17 181 17 [1,3,0,0,15,10,9,0,14,12,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145536 : Forces 17 181 17 [1,3,16,0,15,10,9,0,14,12,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step145537 : Forces 17 181 17 [1,3,0,16,15,10,9,0,14,12,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145538 : Forces 17 181 17 [1,3,0,0,15,10,9,16,14,12,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step167890 : Forces 17 181 18 [1,3,0,0,15,10,9,0,14,12,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step167891 : Forces 17 181 18 [1,3,17,0,15,10,9,0,14,12,16,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step167892 : Forces 17 181 18 [1,3,0,17,15,10,9,0,14,12,16,8,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 42 ?_
  decide +kernel

theorem step167893 : Forces 17 181 18 [1,3,0,0,15,10,9,17,14,12,16,8,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step167894 : Forces 17 181 18 [1,3,0,0,15,10,9,0,14,12,16,8,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step145539 : Forces 17 181 17 [1,3,0,0,15,10,9,0,14,12,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167891⟩, step167892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145540 : Forces 17 181 17 [1,3,0,0,15,10,9,0,14,12,0,8,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step114697 : Forces 17 181 16 [1,3,0,0,15,10,9,0,14,12,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145536⟩, step145537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145538⟩, True.intro⟩, True.intro⟩, step145539⟩, True.intro⟩, step145540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114698 : Forces 17 181 16 [1,3,0,0,0,10,9,15,14,12,0,8,0,6,5,2] [] Required := by
  refine priced 4999 [(294,p 0x4283586cc5a862d23cd24418820c2),(294,p 0x42835864c5a85ad23cd24418820c2),(1471,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step114699 : Forces 17 181 16 [1,3,0,0,0,10,9,0,14,12,15,8,0,6,5,2] [] Required := by
  refine priced 101 [(2,p 0x2141ac20d5906a8735264c41c5a0c5513c718838c2),(1,p 0x2141ac20d5906a86b5264b41c520c4d13c718838c2),(5,p 0x8506b06b5654941c420c3cd24418820c2),(3,p 0xd6b442102c91c318818c2),(17,p 0x842059218c6)] ?_
  decide +kernel

theorem step114700 : Forces 17 181 16 [1,3,0,0,0,10,9,0,14,12,0,8,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90855 : Forces 17 181 15 [1,3,0,0,0,10,9,0,14,12,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114695⟩, step114696⟩, step114697⟩, True.intro⟩, True.intro⟩, step114698⟩, True.intro⟩, True.intro⟩, step114699⟩, True.intro⟩, step114700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90856 : Forces 17 181 15 [1,3,0,0,0,10,9,0,0,12,14,8,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(384,p 0x2141ac1ad59754941c420c3cd24418820c2),(385,p 0x2642102c91c318818c2),(769,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step90857 : Forces 17 181 15 [1,3,0,0,0,10,9,0,0,12,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71735 : Forces 17 181 14 [1,3,0,0,0,10,9,0,0,12,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90851⟩, step90852⟩, step90853⟩, True.intro⟩, True.intro⟩, step90854⟩, step90855⟩, True.intro⟩, step90856⟩, True.intro⟩, step90857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53798 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,12,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71735
  decide +kernel

theorem step53799 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,0,12,8,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566d95ca41c4a0c44f2c518828c2),(370,p 0xd6b4aa642102c91c318818c2),(2222,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step53800 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,0,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x216d964b41c520c4cf34618830c2),(4,p 0x216d95cb41c520c44f34618830c2),(12,p 0x1d6d95ca41c4a0c44f34518828c2),(8,p 0x1965754941c420c3cb24418820c2),(4,p 0xcaeaa2420e3491c318818c2),(2,p 0x2eaa642102c91c318818c2)] ?_
  decide +kernel

theorem step28856 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step53792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53793⟩, step53794⟩, step53795⟩, True.intro⟩, True.intro⟩, step53796⟩, step53797⟩, step53798⟩, step53799⟩, True.intro⟩, step53800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12077 : Forces 17 181 11 [1,3,0,0,0,10,9,0,0,0,0,8,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28856
  decide +kernel

theorem step12078 : Forces 17 181 11 [1,3,0,0,0,0,9,10,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10001 [(448,p 0x10a0d61f6d92d2814939344f2c518828c2),(45,p 0x10a0d61d657292814939344d2c418820c2),(314,p 0x10a0d61b657292814939144d2c418820c2),(45,p 0x10a0d61b657292814939144d24418820c2),(90,p 0x10a0d619655292812939144d24418820c2),(224,p 0x35ad2ea92948f2c91c318818c2),(1973,p 0x5d525291a59218c6),(45,p 0x5ca528318c)] ?_
  decide +kernel

theorem step12079 : Forces 17 181 11 [1,3,0,0,0,0,9,0,10,0,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0d61d64c524b94839344f2c518828c2),(477,p 0x6b5a655294910840f2c91c318818c2),(476,p 0x5ca528318c)] ?_
  decide +kernel

theorem step53801 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,10,0,8,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step53802 : Forces 17 181 13 [1,3,12,0,0,0,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step53803 : Forces 17 181 13 [1,3,0,12,0,0,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(333,p 0x8506b0f9ab5195ca41c9a239482c518828c2),(167,p 0x8506b0e98b51954a41c9a239482c518828c2),(333,p 0x8506b0d98b51754941c89e31482c418820c2),(167,p 0x8506b0c98b51754941c89e314824418820c2),(2167,p 0x2d6b26421034529418c6),(333,p 0x318c)] ?_
  decide +kernel

end Pure17L181
