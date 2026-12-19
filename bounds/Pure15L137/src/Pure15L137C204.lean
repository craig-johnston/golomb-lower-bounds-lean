import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2580 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa990628f34518828c2),(2,p 0x75d2d6a2eaa688e628d24418820c2),(2,p 0x1d2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6146 : Forces 15 137 11 [1,3,9,0,8,0,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d54c831478c41852082902),(2,p 0x3ae96b51755344731468841842082102),(2,p 0xe96b5954d13c63142108)] ?_
  decide +kernel

theorem step6147 : Forces 15 137 11 [1,3,9,10,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d396a32baa99062873103186),(2,p 0x3ae96b5175534473143188),(2,p 0x74b5acaa689e318a)] ?_
  decide +kernel

theorem step6148 : Forces 15 137 11 [1,3,9,0,8,10,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1d74e5a8baea92730839478c41862083102),(715,p 0xd96b59544739c2108),(2142,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step14236 : Forces 15 137 12 [1,3,9,0,8,0,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step14237 : Forces 15 137 12 [1,3,9,11,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step14238 : Forces 15 137 12 [1,3,9,0,8,11,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0xeba72d4657290712830841478c41862083102),(715,p 0x3ab96b51544841c2108),(714,p 0x192d6b264210),(714,p 0x264210)] ?_
  decide +kernel

theorem step14239 : Forces 15 137 12 [1,3,9,0,8,0,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d45ca4a0524e44831468a41852082902),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step14240 : Forces 15 137 12 [1,3,9,0,8,0,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step14241 : Forces 15 137 12 [1,3,9,0,8,0,10,0,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e4c831478c41852082902),(434,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step14242 : Forces 15 137 12 [1,3,9,0,8,0,10,0,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8baa4a0e44731468a41852082902),(1429,p 0xb5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step6149 : Forces 15 137 11 [1,3,9,0,8,0,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14237⟩, True.intro⟩, step14238⟩, True.intro⟩, step14239⟩, step14240⟩, True.intro⟩, step14241⟩, step14242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6150 : Forces 15 137 11 [1,3,9,0,8,0,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c831468c41852082902),(1,p 0x631825291e318c)] ?_
  decide +kernel

theorem step6151 : Forces 15 137 11 [1,3,9,0,8,0,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(180,p 0x1d74e5a872d25d754931478e41862083102),(180,p 0x1d74e5a872d25d554931478c41862083102),(541,p 0x1d74c5a85ad255544731468a41852082902),(90,p 0x3a5ad64d13c63142108),(180,p 0xe96b5933c63182108),(1081,p 0x64b5ac89e318c)] ?_
  decide +kernel

theorem step6152 : Forces 15 137 11 [1,3,9,0,8,0,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195d54c831478c41852082902),(434,p 0x1cc6154d13c63142108)] ?_
  decide +kernel

theorem step6153 : Forces 15 137 11 [1,3,9,0,8,0,0,0,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb51755344731468c41852082902),(769,p 0x16b5954513c63142108),(770,p 0x5ad65514463182108),(769,p 0x5ad65513c63182108),(769,p 0x2d6b2689e318c)] ?_
  decide +kernel

theorem step2581 : Forces 15 137 10 [1,3,9,0,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6147⟩, True.intro⟩, step6148⟩, step6149⟩, step6150⟩, step6151⟩, True.intro⟩, step6152⟩, step6153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2582 : Forces 15 137 10 [1,3,0,9,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3ae9cb5195d54c8314398834518828c2),(434,p 0x74b5acaa689e318a1c318818c2)] ?_
  decide +kernel

theorem step6154 : Forces 15 137 11 [1,3,0,0,8,9,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e610728f34518828c2),(2,p 0x3ae96b51755320e60e728d24418820c2),(2,p 0x74b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step6155 : Forces 15 137 11 [1,3,10,0,8,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1d74e5a8baea92730839478c41862083102),(715,p 0xd96b59544739c2108),(2142,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step6156 : Forces 15 137 11 [1,3,0,10,8,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(96,p 0x1d74e5a8eaea94730a39449c83c718838c2),(769,p 0x1d74e5a8caea92730839439c834518828c2),(145,p 0xeae5ad455544739839ca24418820c2)] ?_
  decide +kernel

theorem step14243 : Forces 15 137 12 [1,3,0,0,8,9,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250610828f34518828c2),(2,p 0xeba5ad45d5250710830d24418820c2),(2,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step14244 : Forces 15 137 12 [1,3,11,0,8,9,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0xeba72d4657290714830941478c41862083102),(384,p 0xeba72d4657290712830841478c41852082902),(769,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14245 : Forces 15 137 12 [1,3,0,11,8,9,10,0,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step25402 : Forces 15 137 13 [1,3,0,0,8,9,10,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step25403 : Forces 15 137 13 [1,3,12,0,8,9,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x75d396a3a5a502d2714930a49488e41872083902),(476,p 0x3ae9cb5192d2814938a49878c41862083102),(1111,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25404 : Forces 15 137 13 [1,3,0,12,8,9,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c96940a49c4a4c34518828c2),(434,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step25405 : Forces 15 137 13 [1,3,0,0,8,9,10,11,12,6,0,0,5,2] [] Required := by
  refine priced 9999 [(75,p 0xeba72d4396916b4113c618830c2),(18,p 0xeba72d4316916b41134618830c2),(75,p 0xeba72d4316916b40f34618830c2),(654,p 0xeba72d4316916b40f34518828c2),(38,p 0x75d2d6a16b48d24318818c2),(37,p 0xe98b5891c318818c2),(262,p 0xe96b5891c318818c2),(37,p 0x3a5ad61c318818c2),(150,p 0x6cb5ac18c6),(56,p 0x64b5ac18c6)] ?_
  decide +kernel

theorem step25406 : Forces 15 137 13 [1,3,0,0,8,9,10,11,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a50292712930d2c518828c2)] ?_
  decide +kernel

theorem step25407 : Forces 15 137 13 [1,3,0,0,8,9,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14246 : Forces 15 137 12 [1,3,0,0,8,9,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25403⟩, step25404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25405⟩, True.intro⟩, step25406⟩, step25407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14247 : Forces 15 137 12 [1,3,0,0,8,9,10,0,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step14248 : Forces 15 137 12 [1,3,0,0,8,9,10,0,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step25408 : Forces 15 137 13 [1,3,0,0,8,9,10,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25409 : Forces 15 137 13 [1,3,12,0,8,9,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25410 : Forces 15 137 13 [1,3,0,12,8,9,10,0,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33273 : Forces 15 137 14 [1,3,0,0,8,9,10,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33274 : Forces 15 137 14 [1,3,13,0,8,9,10,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33275 : Forces 15 137 14 [1,3,0,13,8,9,10,12,0,6,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33276 : Forces 15 137 14 [1,3,0,0,8,9,10,12,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33277 : Forces 15 137 14 [1,3,0,0,8,9,10,12,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25411 : Forces 15 137 13 [1,3,0,0,8,9,10,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33274⟩, step33275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33276⟩, True.intro⟩, step33277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25412 : Forces 15 137 13 [1,3,0,0,8,9,10,0,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25413 : Forces 15 137 13 [1,3,0,0,8,9,10,0,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14249 : Forces 15 137 12 [1,3,0,0,8,9,10,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25409⟩, step25410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25411⟩, step25412⟩, True.intro⟩, step25413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6157 : Forces 15 137 11 [1,3,0,0,8,9,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14244⟩, step14245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14246⟩, step14247⟩, True.intro⟩, step14248⟩, step14249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14250 : Forces 15 137 12 [1,3,0,0,8,9,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14251 : Forces 15 137 12 [1,3,11,0,8,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(263,p 0xeba72d464b4a0a94730839478c41862083102),(263,p 0xeba72d464b4a0a92730839478c41862083102),(263,p 0xeba72d45cb4a0a90730839468a41852082902),(790,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step14252 : Forces 15 137 12 [1,3,0,11,8,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0xeba72d464b4a0a94730939441c834618830c2),(114,p 0xeba72d464b4a0a92730839439c834618830c2),(340,p 0xeba72d464b4a0a92730839439c834518828c2),(114,p 0x75d396a325a5054939841ca34518828c2)] ?_
  decide +kernel

theorem step25414 : Forces 15 137 13 [1,3,0,0,8,9,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step25415 : Forces 15 137 13 [1,3,12,0,8,9,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x75d396a3a5a502d2714930a49488e41872083902),(476,p 0x3ae9cb5192d2814938a49878c41862083102),(1111,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25416 : Forces 15 137 13 [1,3,0,12,8,9,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step25417 : Forces 15 137 13 [1,3,0,0,8,9,11,10,12,6,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step25418 : Forces 15 137 13 [1,3,0,0,8,9,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a50292712930d2c518828c2)] ?_
  decide +kernel

theorem step25419 : Forces 15 137 13 [1,3,0,0,8,9,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step14253 : Forces 15 137 12 [1,3,0,0,8,9,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25415⟩, step25416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25417⟩, True.intro⟩, step25418⟩, step25419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14254 : Forces 15 137 12 [1,3,0,0,8,9,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step14255 : Forces 15 137 12 [1,3,0,0,8,9,0,10,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step25420 : Forces 15 137 13 [1,3,0,0,8,9,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25421 : Forces 15 137 13 [1,3,12,0,8,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25422 : Forces 15 137 13 [1,3,0,12,8,9,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33278 : Forces 15 137 14 [1,3,0,0,8,9,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33279 : Forces 15 137 14 [1,3,13,0,8,9,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33280 : Forces 15 137 14 [1,3,0,13,8,9,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step33281 : Forces 15 137 14 [1,3,0,0,8,9,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step33282 : Forces 15 137 14 [1,3,0,0,8,9,12,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25423 : Forces 15 137 13 [1,3,0,0,8,9,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33279⟩, step33280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33281⟩, True.intro⟩, step33282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25424 : Forces 15 137 13 [1,3,0,0,8,9,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25425 : Forces 15 137 13 [1,3,0,0,8,9,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14256 : Forces 15 137 12 [1,3,0,0,8,9,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25421⟩, step25422⟩, True.intro⟩, True.intro⟩, step25423⟩, True.intro⟩, step25424⟩, True.intro⟩, step25425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6158 : Forces 15 137 11 [1,3,0,0,8,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14251⟩, step14252⟩, True.intro⟩, True.intro⟩, step14253⟩, True.intro⟩, step14254⟩, True.intro⟩, step14255⟩, step14256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6159 : Forces 15 137 11 [1,3,0,0,8,9,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step6160 : Forces 15 137 11 [1,3,0,0,8,9,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x1d398b1cc51d5d728e612728f34618830c2),(586,p 0x1d398b1cc5195d524e610728f34518828c2),(126,p 0x1d398b1cc5175d320e610728d2c418820c2),(83,p 0x1d398b1cc51755320e610728d24418820c2),(251,p 0x318c2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step6161 : Forces 15 137 11 [1,3,0,0,8,9,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2583 : Forces 15 137 10 [1,3,0,0,8,9,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6155⟩, step6156⟩, True.intro⟩, True.intro⟩, step6157⟩, step6158⟩, step6159⟩, True.intro⟩, step6160⟩, step6161⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
