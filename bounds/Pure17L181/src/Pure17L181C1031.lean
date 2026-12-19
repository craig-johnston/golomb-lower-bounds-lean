import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53180 : Forces 17 181 13 [1,3,0,0,9,10,0,0,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51965728e612728f34618830c2),(4,p 0x10c309ab5195d728e610728f34618830c2),(12,p 0x10c2e9ab5195d524e610728f34518828c2),(8,p 0x10b6c98b51755320e60e728b24418820c2),(4,p 0x6d964b5a8aa288e73091c318818c2),(2,p 0x6d92d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step53181 : Forces 17 181 13 [1,3,12,0,9,10,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b59344739c2108)] ?_
  decide +kernel

theorem step53182 : Forces 17 181 13 [1,3,0,12,9,10,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(57,p 0x86184e5a8cb2b94730939441c83c718838c2),(114,p 0x86184d5a8cb2b94730939439c834618830c2),(400,p 0x86184d5a8caeb94730839439c834618830c2),(58,p 0x86174d5a8caea92730839439c834618830c2),(57,p 0x8616cc5a8caea92730839439c834618830c2),(57,p 0x8616cc5a8caea92730839439c834518828c2),(171,p 0x42db262d45d54c839839ca24418820c2)] ?_
  decide +kernel

theorem step53183 : Forces 17 181 13 [1,3,0,0,9,10,12,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(422,p 0x8618505a8db25a0e29061482913c718838c2),(74,p 0x86184e5a8cb25a0e29061482913c718838c2),(55,p 0x86164c5a8baa520e250610828f2c518828c2),(331,p 0x1f6572d6a2a990838b1c318818c2),(128,p 0x1b64b5aca9084091c318818c2),(230,p 0x1b64b5ac99084091c318818c2),(220,p 0x318c264210)] ?_
  decide +kernel

theorem step89338 : Forces 17 181 15 [1,3,0,0,9,10,0,12,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89339 : Forces 17 181 15 [1,3,14,0,9,10,0,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step89340 : Forces 17 181 15 [1,3,0,14,9,10,0,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x430c272d464c4a0b94730939441c834618830c2),(278,p 0x430ba62d464b4a0a92730839439c834618830c2),(185,p 0x21759316a2e52504c839839ca24418820c2),(186,p 0x216d9316a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step89341 : Forces 17 181 15 [1,3,0,0,9,10,14,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(144,p 0x430c282d464c4a05a4e29261492913c718838c2),(185,p 0x430c272d464c4a05a4e292614929134618830c2),(124,p 0x430c272d464b4a0524e292612929134618830c2),(205,p 0x430ba6ad464b4a0524e292612928f34618830c2),(556,p 0x1d6572d6a1494891c318818c2)] ?_
  decide +kernel

theorem step111369 : Forces 17 181 16 [1,3,0,0,9,10,0,12,14,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad4316918b41728e612728f34618830c2),(4,p 0x430c26ad4316916b41728e610728f34618830c2),(12,p 0x430ba6ad4316916b41524e610728f34518828c2),(8,p 0x216d9316a16b49320e60e728b24418820c2),(4,p 0x6d964b5a888e73091c318818c2),(2,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111370 : Forces 17 181 16 [1,3,15,0,9,10,0,12,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step111371 : Forces 17 181 16 [1,3,0,15,9,10,0,12,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step111372 : Forces 17 181 16 [1,3,0,0,9,10,15,12,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step111373 : Forces 17 181 16 [1,3,0,0,9,10,0,12,14,8,15,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c7314318918c41728e612729134618830c2),(277,p 0x85b318b18c51320e60e728d24418820c2),(278,p 0x1d318c0e73891c318818c2),(278,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step140693 : Forces 17 181 17 [1,3,0,0,9,10,0,12,14,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step140694 : Forces 17 181 17 [1,3,16,0,9,10,0,12,14,8,0,15,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step140695 : Forces 17 181 17 [1,3,0,16,9,10,0,12,14,8,0,15,0,6,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(454,p 0x10a0d61b316a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step140696 : Forces 17 181 17 [1,3,0,0,9,10,16,12,14,8,0,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step140697 : Forces 17 181 17 [1,3,0,0,9,10,0,12,14,8,16,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step140698 : Forces 17 181 17 [1,3,0,0,9,10,0,12,14,8,0,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111374 : Forces 17 181 16 [1,3,0,0,9,10,0,12,14,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140694⟩, step140695⟩, True.intro⟩, True.intro⟩, step140696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140697⟩, True.intro⟩, step140698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111375 : Forces 17 181 16 [1,3,0,0,9,10,0,12,14,8,0,0,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step89342 : Forces 17 181 15 [1,3,0,0,9,10,0,12,14,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111370⟩, step111371⟩, True.intro⟩, True.intro⟩, step111372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111373⟩, step111374⟩, step111375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89343 : Forces 17 181 15 [1,3,0,0,9,10,0,12,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 10001 [(513,p 0x430a0c58e628c98941728e612729134618830c2),(128,p 0x4309cc58d628c96941524e610728f34618830c2),(128,p 0x10b263165494a088e730b1c318818c2),(257,p 0x3a63185494a088e730b1c318818c2),(384,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step111376 : Forces 17 181 16 [1,3,0,0,9,10,0,12,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111377 : Forces 17 181 16 [1,3,15,0,9,10,0,12,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step111378 : Forces 17 181 16 [1,3,0,15,9,10,0,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(435,p 0x2141ac3a62d464b4a0a92730839439c834518828c2),(434,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step140699 : Forces 17 181 17 [1,3,0,0,9,10,15,12,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140700 : Forces 17 181 17 [1,3,16,0,9,10,15,12,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step140701 : Forces 17 181 17 [1,3,0,16,9,10,15,12,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step164059 : Forces 17 181 18 [1,3,0,0,9,10,15,12,16,8,0,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164060 : Forces 17 181 18 [1,3,17,0,9,10,15,12,16,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step164061 : Forces 17 181 18 [1,3,0,17,9,10,15,12,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step164062 : Forces 17 181 18 [1,3,0,0,9,10,15,12,16,8,17,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164063 : Forces 17 181 18 [1,3,0,0,9,10,15,12,16,8,0,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step140702 : Forces 17 181 17 [1,3,0,0,9,10,15,12,16,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164060⟩, step164061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164062⟩, True.intro⟩, step164063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140703 : Forces 17 181 17 [1,3,0,0,9,10,15,12,0,8,16,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step140704 : Forces 17 181 17 [1,3,0,0,9,10,15,12,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111379 : Forces 17 181 16 [1,3,0,0,9,10,15,12,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140700⟩, step140701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140702⟩, True.intro⟩, step140703⟩, True.intro⟩, step140704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140705 : Forces 17 181 17 [1,3,0,0,9,10,0,12,15,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step140706 : Forces 17 181 17 [1,3,16,0,9,10,0,12,15,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step140707 : Forces 17 181 17 [1,3,0,16,9,10,0,12,15,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step140708 : Forces 17 181 17 [1,3,0,0,9,10,16,12,15,8,0,14,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step140709 : Forces 17 181 17 [1,3,0,0,9,10,0,12,15,8,16,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step140710 : Forces 17 181 17 [1,3,0,0,9,10,0,12,15,8,0,14,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step111380 : Forces 17 181 16 [1,3,0,0,9,10,0,12,15,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140706⟩, step140707⟩, True.intro⟩, True.intro⟩, step140708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140709⟩, True.intro⟩, step140710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111381 : Forces 17 181 16 [1,3,0,0,9,10,0,12,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(1,p 0x6b5a25290e73891c318818c2),(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step111382 : Forces 17 181 16 [1,3,0,0,9,10,0,12,0,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98941728e612728f34618830c2),(51,p 0x84d5a8c96941728e610728f34618830c2),(100,p 0x7cc5a8c96941724e610728f34518828c2),(244,p 0x74c5a8c96941524e610728f34518828c2),(99,p 0x74c5a8c96941524e610728f2c518828c2),(300,p 0x64c5a8b94941320e60e728d24418820c2),(191,p 0x325ad45494a088e730b24318818c2),(4,p 0x325ad45494a088e730b1c318818c2),(4,p 0xc96b50a4a488e730b1c318818c2),(144,p 0xc96b50a4a488e73091c318818c2),(78,p 0x5ad625290e73891c318818c2),(27,p 0xb5ac4a521ce71218c6)] ?_
  decide +kernel

theorem step89344 : Forces 17 181 15 [1,3,0,0,9,10,0,12,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111377⟩, step111378⟩, True.intro⟩, True.intro⟩, step111379⟩, True.intro⟩, step111380⟩, True.intro⟩, step111381⟩, True.intro⟩, step111382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89345 : Forces 17 181 15 [1,3,0,0,9,10,0,12,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96941524e610728f34518828c2),(1,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71546 : Forces 17 181 14 [1,3,0,0,9,10,0,12,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89339⟩, step89340⟩, True.intro⟩, True.intro⟩, step89341⟩, True.intro⟩, step89342⟩, True.intro⟩, step89343⟩, step89344⟩, step89345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53184 : Forces 17 181 13 [1,3,0,0,9,10,0,12,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71546
  decide +kernel

theorem step89346 : Forces 17 181 15 [1,3,0,0,9,10,0,0,12,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e612728f34618830c2),(4,p 0x86184d5a862d25d728e610728f34618830c2),(12,p 0x86174d5a862d25d524e610728f34518828c2),(8,p 0x85b64c5a85ad255320e60e728b24418820c2),(4,p 0x1b6592d6a2288e73091c318818c2),(2,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89347 : Forces 17 181 15 [1,3,14,0,9,10,0,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884202108)] ?_
  decide +kernel

theorem step89348 : Forces 17 181 15 [1,3,0,14,9,10,0,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x430be6ad431692ea94730939439c834618830c2)] ?_
  decide +kernel

theorem step89349 : Forces 17 181 15 [1,3,0,0,9,10,14,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 102 [(1,p 0x430c282d43569325a0e2d061482913c718838c2),(2,p 0x430c272d43169325a0e290614829134618830c2),(4,p 0x430be6ad431692e520e290612828f34618830c2),(4,p 0x1d6572d6a1084091c318818c2),(1,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step89350 : Forces 17 181 15 [1,3,0,0,9,10,0,14,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x430c272d4316918b41728e614729134618830c2),(351,p 0x430be6ad4316916b41528e612728f34618830c2),(351,p 0x1d6572d6a0e73891c318818c2),(175,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step89351 : Forces 17 181 15 [1,3,0,0,9,10,0,0,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x430a0c58e628631265728e612728f34618830c2),(1111,p 0x1d318c2678e730b1c318818c2),(555,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step111383 : Forces 17 181 16 [1,3,0,0,9,10,0,0,12,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111384 : Forces 17 181 16 [1,3,15,0,9,10,0,0,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step111385 : Forces 17 181 16 [1,3,0,15,9,10,0,0,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(556,p 0x2141ac426ad4316932a94730939439c834618830c2),(277,p 0x2141ac3a62d431692ea92730839439c834618830c2),(278,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step140711 : Forces 17 181 17 [1,3,0,0,9,10,15,0,12,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140712 : Forces 17 181 17 [1,3,16,0,9,10,15,0,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140713 : Forces 17 181 17 [1,3,0,16,9,10,15,0,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step164064 : Forces 17 181 18 [1,3,0,0,9,10,15,16,12,8,0,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164065 : Forces 17 181 18 [1,3,17,0,9,10,15,16,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164066 : Forces 17 181 18 [1,3,0,17,9,10,15,16,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step164067 : Forces 17 181 18 [1,3,0,0,9,10,15,16,12,8,17,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 31 ?_
  decide +kernel

theorem step164068 : Forces 17 181 18 [1,3,0,0,9,10,15,16,12,8,0,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step140714 : Forces 17 181 17 [1,3,0,0,9,10,15,16,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164065⟩, step164066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164067⟩, True.intro⟩, step164068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140715 : Forces 17 181 17 [1,3,0,0,9,10,15,0,12,8,16,14,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a9325a0e2d061482933c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step140716 : Forces 17 181 17 [1,3,0,0,9,10,15,0,12,8,0,14,16,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x4282d4316932620e2d0614829344718838c2),(46,p 0x4282d4316932620e29061282913c618830c2),(2,p 0x427ad43169325a0e29061282913c618830c2),(78,p 0x426ad431692e5a0e290610828f34618830c2),(321,p 0x4262d431692e520e250610828f34518828c2),(379,p 0x19316a16b495250710830d2c418820c2),(81,p 0x19316a16b495250710830b24418820c2),(308,p 0xc96b50b5a4a90838b1c318818c2),(14,p 0xb5ac89083891c318818c2),(43,p 0x2d6b1084091c318818c2),(964,p 0x5ad621081218c6)] ?_
  decide +kernel

theorem step111386 : Forces 17 181 16 [1,3,0,0,9,10,15,0,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140712⟩, step140713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140714⟩, True.intro⟩, True.intro⟩, step140715⟩, True.intro⟩, step140716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111387 : Forces 17 181 16 [1,3,0,0,9,10,0,15,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4272d4316918b41728e614729134618830c2),(351,p 0x2141ac426ad4316916b41528e612728f34618830c2),(526,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111388 : Forces 17 181 16 [1,3,0,0,9,10,0,0,12,8,15,14,0,6,5,2] [] Required := by
  refine priced 9997 [(168,p 0x2141ac20d5906a86b5265728e61472913c718838c2),(168,p 0x10a0d6106ac735465728e612728f34618830c2),(168,p 0x10a0d6106ac6b5465728e612728f34618830c2),(168,p 0x10a0d6106ac6b545d528e612728f34618830c2),(420,p 0xd6b488e73891c318818c2),(169,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step111389 : Forces 17 181 16 [1,3,0,0,9,10,0,0,12,8,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89352 : Forces 17 181 15 [1,3,0,0,9,10,0,0,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111384⟩, step111385⟩, True.intro⟩, True.intro⟩, step111386⟩, step111387⟩, True.intro⟩, True.intro⟩, step111388⟩, True.intro⟩, step111389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89353 : Forces 17 181 15 [1,3,0,0,9,10,0,0,12,8,0,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71547 : Forces 17 181 14 [1,3,0,0,9,10,0,0,12,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89347⟩, step89348⟩, True.intro⟩, True.intro⟩, step89349⟩, step89350⟩, True.intro⟩, True.intro⟩, step89351⟩, step89352⟩, step89353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53185 : Forces 17 181 13 [1,3,0,0,9,10,0,0,12,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71547
  decide +kernel

theorem step53186 : Forces 17 181 13 [1,3,0,0,9,10,0,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9998 [(123,p 0x861418b20c51b6572ce61472913c718838c2),(371,p 0x861418b1cc51965728e612729134618830c2),(62,p 0x861418b1ac5195d728e610728f34618830c2),(61,p 0x861398b1ac5195d524e610728f34618830c2),(247,p 0x7cc630aa678e730b1c318818c2),(124,p 0x6cc630aa278e730b1c318818c2),(370,p 0x1b318c2688e73891c318818c2)] ?_
  decide +kernel

theorem step89354 : Forces 17 181 15 [1,3,0,0,9,10,0,0,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e612728f34618830c2),(4,p 0x8506b109ab5195d728e610728f34618830c2),(12,p 0x8506b0e9ab5195d524e610728f34518828c2),(8,p 0x84d6b0c98b51755320e60e728b24418820c2),(4,p 0x6b5a64b5a8aa288e73091c318818c2),(2,p 0x6b5a2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step89355 : Forces 17 181 15 [1,3,14,0,9,10,0,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59344739c2108)] ?_
  decide +kernel

theorem step89356 : Forces 17 181 15 [1,3,0,14,9,10,0,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8caea92730839439c834518828c2),(1,p 0x16b59344739c18c6)] ?_
  decide +kernel

theorem step89357 : Forces 17 181 15 [1,3,0,0,9,10,14,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x4283588505a8db25a0e29061482913c718838c2),(254,p 0x42835884e5a8cae520e290612828f34618830c2),(64,p 0x4283586cc5a8cae520e250610828f34618830c2),(476,p 0x1ad68b5aca9084091c318818c2),(286,p 0x264210)] ?_
  decide +kernel

theorem step111390 : Forces 17 181 16 [1,3,0,0,9,10,0,14,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111391 : Forces 17 181 16 [1,3,15,0,9,10,0,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step111392 : Forces 17 181 16 [1,3,0,15,9,10,0,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(435,p 0x2141ac3a62d464b4a0a92730839439c834518828c2),(434,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step140717 : Forces 17 181 17 [1,3,0,0,9,10,15,14,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140718 : Forces 17 181 17 [1,3,16,0,9,10,15,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step140719 : Forces 17 181 17 [1,3,0,16,9,10,15,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step164069 : Forces 17 181 18 [1,3,0,0,9,10,15,14,16,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164070 : Forces 17 181 18 [1,3,17,0,9,10,15,14,16,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step164071 : Forces 17 181 18 [1,3,0,17,9,10,15,14,16,8,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step164072 : Forces 17 181 18 [1,3,0,0,9,10,15,14,16,8,17,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 29 ?_
  decide +kernel

theorem step164073 : Forces 17 181 18 [1,3,0,0,9,10,15,14,16,8,0,12,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step140720 : Forces 17 181 17 [1,3,0,0,9,10,15,14,16,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164070⟩, step164071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164072⟩, True.intro⟩, step164073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140721 : Forces 17 181 17 [1,3,0,0,9,10,15,14,0,8,16,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step140722 : Forces 17 181 17 [1,3,0,0,9,10,15,14,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111393 : Forces 17 181 16 [1,3,0,0,9,10,15,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140718⟩, step140719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140720⟩, True.intro⟩, step140721⟩, True.intro⟩, step140722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111394 : Forces 17 181 16 [1,3,0,0,9,10,0,14,15,8,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac4272d4316918b41528e612729134618830c2),(666,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111395 : Forces 17 181 16 [1,3,0,0,9,10,0,14,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(1,p 0x6b5a25290e73891c318818c2),(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step111396 : Forces 17 181 16 [1,3,0,0,9,10,0,14,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89358 : Forces 17 181 15 [1,3,0,0,9,10,0,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111391⟩, step111392⟩, True.intro⟩, True.intro⟩, step111393⟩, True.intro⟩, step111394⟩, True.intro⟩, step111395⟩, True.intro⟩, step111396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89359 : Forces 17 181 15 [1,3,0,0,9,10,0,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 9999 [(163,p 0x4283588505a86ad265728e61472913c718838c2),(325,p 0x42835884e5a862d265528e612729134618830c2),(81,p 0x42835884e5a862d25d528e612728f34618830c2),(81,p 0x4283587cd5a862d25d528e612728f34618830c2),(570,p 0x1ad68b5ac88e73891c318818c2),(325,p 0x2239ce)] ?_
  decide +kernel

theorem step89360 : Forces 17 181 15 [1,3,0,0,9,10,0,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 10000 [(299,p 0x42835841ab20d51b65728e61472913c718838c2),(223,p 0x42835841ab20d51b65528e612728f34618830c2),(25,p 0x42835839ab1ad5195d524e610728f34618830c2),(846,p 0xd6b4aa278e730b1c318818c2),(149,p 0x264210)] ?_
  decide +kernel

theorem step89361 : Forces 17 181 15 [1,3,0,0,9,10,0,0,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e612728f34618830c2),(4,p 0x109ab5195d728e610728f34618830c2),(12,p 0xe9ab5195d524e610728f34518828c2),(8,p 0xc98b51755320e60e728b24418820c2),(4,p 0x64b5a8aa288e73091c318818c2),(2,p 0x2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step71548 : Forces 17 181 14 [1,3,0,0,9,10,0,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89355⟩, step89356⟩, True.intro⟩, True.intro⟩, step89357⟩, step89358⟩, step89359⟩, True.intro⟩, step89360⟩, True.intro⟩, step89361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53187 : Forces 17 181 13 [1,3,0,0,9,10,0,0,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71548
  decide +kernel

theorem step53188 : Forces 17 181 13 [1,3,0,0,9,10,0,0,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 9999 [(155,p 0x4309ab51965728e612728f34618830c2),(155,p 0x4309ab5195d728e610728f34618830c2),(465,p 0x42e9ab5195d524e610728f34518828c2),(155,p 0x1964b5a8aa688e730b1c318818c2),(155,p 0x195cb5a8aa688e730b1c318818c2),(155,p 0x195cb5a8aa288e73091c318818c2),(78,p 0x192d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step28788 : Forces 17 181 12 [1,3,0,0,9,10,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53181⟩, step53182⟩, True.intro⟩, True.intro⟩, step53183⟩, step53184⟩, step53185⟩, True.intro⟩, step53186⟩, step53187⟩, step53188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11926 : Forces 17 181 11 [1,3,0,0,9,10,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28788
  decide +kernel

theorem step53189 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41ca92628f34618830c2),(4,p 0x10c309ab5195cb41ca90628f34618830c2),(12,p 0x10c2e9ab5195ca41c990628f34518828c2),(8,p 0x10b6c98b51754941c88e628b24418820c2),(4,p 0xdb2c96b51544841c78c62891c318818c2),(2,p 0x36c96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step53190 : Forces 17 181 13 [1,3,12,0,9,0,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac99084063182108)] ?_
  decide +kernel

theorem step53191 : Forces 17 181 13 [1,3,0,12,9,0,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8616cc5a8cae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step53192 : Forces 17 181 13 [1,3,0,0,9,12,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x8618505a8db25a0e29061482913c718838c2),(192,p 0x8616cc5a8caa520e250610828f2c518828c2),(64,p 0x216d92d6a2a990838b1c318818c2),(641,p 0x1d6572d6a2a890838b1c318818c2),(128,p 0x1b6572d6a2a89083891c318818c2),(385,p 0x318c264210)] ?_
  decide +kernel

theorem step89362 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89363 : Forces 17 181 15 [1,3,14,0,9,0,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1294863182108)] ?_
  decide +kernel

theorem step89364 : Forces 17 181 15 [1,3,0,14,9,0,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9998 [(87,p 0x430c272d464c4a05a4e549314418834618830c2),(348,p 0x430ba6ad464b4a0524e4c8314398834518828c2),(348,p 0x430b662d464b4a0524e4c831439882c518828c2),(260,p 0x42fb262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111397 : Forces 17 181 16 [1,3,0,0,9,14,10,12,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step111398 : Forces 17 181 16 [1,3,15,0,9,14,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step111399 : Forces 17 181 16 [1,3,0,15,9,14,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step111400 : Forces 17 181 16 [1,3,0,0,9,14,10,12,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111401 : Forces 17 181 16 [1,3,0,0,9,14,10,12,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step140723 : Forces 17 181 17 [1,3,0,0,9,14,10,12,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140724 : Forces 17 181 17 [1,3,16,0,9,14,10,12,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step140725 : Forces 17 181 17 [1,3,0,16,9,14,10,12,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8506b109cb519312816938a4984a4a34618830c2),(312,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(313,p 0x2141ac3662d45cb4a0524e2c518828c2),(624,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step140726 : Forces 17 181 17 [1,3,0,0,9,14,10,12,16,8,0,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step140727 : Forces 17 181 17 [1,3,0,0,9,14,10,12,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step140728 : Forces 17 181 17 [1,3,0,0,9,14,10,12,0,8,0,15,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step111402 : Forces 17 181 16 [1,3,0,0,9,14,10,12,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140724⟩, step140725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140726⟩, True.intro⟩, step140727⟩, True.intro⟩, step140728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111403 : Forces 17 181 16 [1,3,0,0,9,14,10,12,0,8,0,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x85b316a2e5a50292712930f2c518828c2),(834,p 0x195cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step89365 : Forces 17 181 15 [1,3,0,0,9,14,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111398⟩, step111399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111400⟩, True.intro⟩, step111401⟩, step111402⟩, step111403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89366 : Forces 17 181 15 [1,3,0,0,9,0,10,12,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step89367 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,8,14,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step111404 : Forces 17 181 16 [1,3,0,0,9,0,10,12,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step111405 : Forces 17 181 16 [1,3,15,0,9,0,10,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step111406 : Forces 17 181 16 [1,3,0,15,9,0,10,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(527,p 0x2141ac3262d45cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step140729 : Forces 17 181 17 [1,3,0,0,9,15,10,12,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140730 : Forces 17 181 17 [1,3,16,0,9,15,10,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step140731 : Forces 17 181 17 [1,3,0,16,9,15,10,12,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step140732 : Forces 17 181 17 [1,3,0,0,9,15,10,12,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step140733 : Forces 17 181 17 [1,3,0,0,9,15,10,12,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step140734 : Forces 17 181 17 [1,3,0,0,9,15,10,12,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step111407 : Forces 17 181 16 [1,3,0,0,9,15,10,12,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140730⟩, step140731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140732⟩, True.intro⟩, step140733⟩, True.intro⟩, step140734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111408 : Forces 17 181 16 [1,3,0,0,9,0,10,12,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step140735 : Forces 17 181 17 [1,3,0,0,9,0,10,12,0,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step140736 : Forces 17 181 17 [1,3,16,0,9,0,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step140737 : Forces 17 181 17 [1,3,0,16,9,0,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step164074 : Forces 17 181 18 [1,3,0,0,9,16,10,12,0,8,15,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step174556 : Forces 17 181 19 [1,3,17,0,9,16,10,12,0,8,15,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step174557 : Forces 17 181 19 [1,3,17,18,9,16,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 38 ?_
  decide +kernel

theorem step174558 : Forces 17 181 19 [1,3,17,0,9,16,10,12,18,8,15,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step174559 : Forces 17 181 19 [1,3,17,0,9,16,10,12,0,8,15,14,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step164075 : Forces 17 181 18 [1,3,17,0,9,16,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164076 : Forces 17 181 18 [1,3,0,17,9,16,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164077 : Forces 17 181 18 [1,3,0,0,9,16,10,12,17,8,15,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step164078 : Forces 17 181 18 [1,3,0,0,9,16,10,12,0,8,15,14,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140738 : Forces 17 181 17 [1,3,0,0,9,16,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164075⟩, step164076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164079 : Forces 17 181 18 [1,3,0,0,9,0,10,12,16,8,15,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164080 : Forces 17 181 18 [1,3,17,0,9,0,10,12,16,8,15,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831468a41852082902)] ?_
  decide +kernel

theorem step164081 : Forces 17 181 18 [1,3,0,17,9,0,10,12,16,8,15,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b564c831439882c518828c2)] ?_
  decide +kernel

theorem step164082 : Forces 17 181 18 [1,3,0,0,9,17,10,12,16,8,15,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step164083 : Forces 17 181 18 [1,3,0,0,9,0,10,12,16,8,15,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step140739 : Forces 17 181 17 [1,3,0,0,9,0,10,12,16,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164080⟩, step164081⟩, True.intro⟩, step164082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140740 : Forces 17 181 17 [1,3,0,0,9,0,10,12,0,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step111409 : Forces 17 181 16 [1,3,0,0,9,0,10,12,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140736⟩, step140737⟩, True.intro⟩, step140738⟩, True.intro⟩, True.intro⟩, step140739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111410 : Forces 17 181 16 [1,3,0,0,9,0,10,12,0,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98940b49ca92628f34618830c2),(51,p 0x84d5a8c96940b49ca90628f34618830c2),(100,p 0x7cc5a8c96940b49c990628f34518828c2),(244,p 0x74c5a8c96940a49c990628f34518828c2),(99,p 0x74c5a8c96940a49c990628f2c518828c2),(300,p 0x64c5a8b94940949c88e628d24418820c2),(191,p 0x325ad45494a078c628b24318818c2),(4,p 0x325ad45494a078c628b1c318818c2),(4,p 0xc96b50a4a478c628b1c318818c2),(144,p 0xc96b50a4a478c62891c318818c2),(78,p 0x5ad625290c63091c318818c2),(27,p 0xb5ac4a5218c61218c6)] ?_
  decide +kernel

theorem step89368 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111405⟩, step111406⟩, True.intro⟩, step111407⟩, True.intro⟩, True.intro⟩, step111408⟩, True.intro⟩, step111409⟩, True.intro⟩, step111410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89369 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96940a49c990628f34518828c2),(1,p 0xcae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step71549 : Forces 17 181 14 [1,3,0,0,9,0,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89363⟩, step89364⟩, True.intro⟩, step89365⟩, True.intro⟩, True.intro⟩, step89366⟩, True.intro⟩, step89367⟩, step89368⟩, step89369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53193 : Forces 17 181 13 [1,3,0,0,9,0,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71549
  decide +kernel

end Pure17L181
