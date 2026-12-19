import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2988 : Forces 15 137 10 [1,6,0,0,0,0,4,0,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32b94839344f34518828c2),(2,p 0x75d2d6a2ea9283913cd24418820c2),(2,p 0x1d2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

theorem step7290 : Forces 15 137 11 [1,6,9,0,0,0,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step7291 : Forces 15 137 11 [1,6,9,10,0,0,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(65,p 0x1d74e5a8eae5a0e55320a40e51872883942),(129,p 0x1d74e5a8cae5a0e5511ca40c51852882942),(387,p 0x1d74e5a8cae520e4d11ca40c51852882942),(129,p 0x1d74e5a8cae520e4d11ca40a51852882942),(64,p 0x3ac96b5154c941c89e2948),(387,p 0x3ab96b5154c841c79a2948),(452,p 0xeae5ad455121071e294a)] ?_
  decide +kernel

theorem step16257 : Forces 15 137 12 [1,6,9,0,10,0,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16258 : Forces 15 137 12 [1,6,9,11,10,0,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16259 : Forces 15 137 12 [1,6,9,0,10,11,4,0,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16260 : Forces 15 137 12 [1,6,9,0,10,0,4,11,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step28052 : Forces 15 137 13 [1,6,9,0,10,0,4,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28053 : Forces 15 137 13 [1,6,9,12,10,0,4,0,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28054 : Forces 15 137 13 [1,6,9,0,10,12,4,0,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step28055 : Forces 15 137 13 [1,6,9,0,10,0,4,12,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step28056 : Forces 15 137 13 [1,6,9,0,10,0,4,0,11,8,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28057 : Forces 15 137 13 [1,6,9,0,10,0,4,0,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16261 : Forces 15 137 12 [1,6,9,0,10,0,4,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step28052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28053⟩, True.intro⟩, step28054⟩, True.intro⟩, step28055⟩, True.intro⟩, True.intro⟩, step28056⟩, step28057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16262 : Forces 15 137 12 [1,6,9,0,10,0,4,0,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16263 : Forces 15 137 12 [1,6,9,0,10,0,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7292 : Forces 15 137 11 [1,6,9,0,10,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16258⟩, True.intro⟩, step16259⟩, True.intro⟩, step16260⟩, step16261⟩, True.intro⟩, step16262⟩, step16263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16264 : Forces 15 137 12 [1,6,9,0,0,10,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step16265 : Forces 15 137 12 [1,6,9,11,0,10,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(323,p 0xeba72d47572d0714831320a40e51872883942),(645,p 0x1d74b5a8ba64a0e21061e2948),(322,p 0x1d64b5a8aa64a0e21061e2948),(323,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step16266 : Forces 15 137 12 [1,6,9,0,11,10,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step16267 : Forces 15 137 12 [1,6,9,0,0,10,4,11,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16268 : Forces 15 137 12 [1,6,9,0,0,10,4,0,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(104,p 0xeba72d439692e5a0e29062688e41872083902),(417,p 0xeba72d439692e5a0e29062678e41862083102),(312,p 0xeba5ad42d692a4a0e21061e58841842082102),(209,p 0xeae5ad444841c5922106),(416,p 0xe96b5912107162108)] ?_
  decide +kernel

theorem step16269 : Forces 15 137 12 [1,6,9,0,0,10,4,0,0,8,11,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0xe9cc58e628eae5a0e29062278e41862083102),(555,p 0xe9cc58e628bae520e25062278a41852082902),(556,p 0x73185512107162108)] ?_
  decide +kernel

theorem step16270 : Forces 15 137 12 [1,6,9,0,0,10,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7293 : Forces 15 137 11 [1,6,9,0,0,10,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16265⟩, step16266⟩, True.intro⟩, True.intro⟩, step16267⟩, step16268⟩, True.intro⟩, step16269⟩, step16270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7294 : Forces 15 137 11 [1,6,9,0,0,0,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1d74e5a8b96940a49caa278a41852082902),(476,p 0x1d74e5a8b94940a49c9a278a41852082902),(477,p 0xeae5ad45494a07962108)] ?_
  decide +kernel

theorem step16271 : Forces 15 137 12 [1,6,9,0,0,0,4,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step16272 : Forces 15 137 12 [1,6,9,11,0,0,4,0,10,8,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0xeba72d439692e5a0e5511ca40e51862883142),(1111,p 0xeae5ad44c841c7962948)] ?_
  decide +kernel

theorem step28058 : Forces 15 137 13 [1,6,9,0,11,0,4,0,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28059 : Forces 15 137 13 [1,6,9,12,11,0,4,0,10,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28060 : Forces 15 137 13 [1,6,9,0,11,12,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step28061 : Forces 15 137 13 [1,6,9,0,11,0,4,12,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step28062 : Forces 15 137 13 [1,6,9,0,11,0,4,0,10,8,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28063 : Forces 15 137 13 [1,6,9,0,11,0,4,0,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16273 : Forces 15 137 12 [1,6,9,0,11,0,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step28058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28059⟩, True.intro⟩, step28060⟩, True.intro⟩, step28061⟩, True.intro⟩, True.intro⟩, step28062⟩, step28063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16274 : Forces 15 137 12 [1,6,9,0,0,11,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16275 : Forces 15 137 12 [1,6,9,0,0,0,4,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16276 : Forces 15 137 12 [1,6,9,0,0,0,4,0,10,8,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16277 : Forces 15 137 12 [1,6,9,0,0,0,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7295 : Forces 15 137 11 [1,6,9,0,0,0,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16272⟩, step16273⟩, step16274⟩, True.intro⟩, step16275⟩, True.intro⟩, True.intro⟩, step16276⟩, step16277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7296 : Forces 15 137 11 [1,6,9,0,0,0,4,0,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1d398b1cc5195ca41c9a278a41852082902)] ?_
  decide +kernel

theorem step7297 : Forces 15 137 11 [1,6,9,0,0,0,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2989 : Forces 15 137 10 [1,6,9,0,0,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7291⟩, step7292⟩, step7293⟩, True.intro⟩, step7294⟩, step7295⟩, True.intro⟩, step7296⟩, step7297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2990 : Forces 15 137 10 [1,6,0,9,0,0,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(37,p 0x3ae9cb51d5cb41caa641483c618830c2),(225,p 0x3ae9cb51754a41c9a2394834518828c2),(38,p 0x3ae9cb51754a41c9a239482c518828c2),(224,p 0x3ae9cb51754a41c99e39482c518828c2),(412,p 0x3ae9ab51754a41c99e39482c418820c2),(225,p 0x3ae98b51754a41c89e31482c418820c2),(75,p 0x3ac96b51554941c89e294824418820c2)] ?_
  decide +kernel

theorem step7298 : Forces 15 137 11 [1,6,0,0,9,0,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16278 : Forces 15 137 12 [1,6,10,0,9,0,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16279 : Forces 15 137 12 [1,6,10,11,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16280 : Forces 15 137 12 [1,6,10,0,9,11,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step16281 : Forces 15 137 12 [1,6,10,0,9,0,4,11,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(164,p 0xeba72d464b4a05a4e54931478a41852082902),(820,p 0xeba72d45ca4a0524e4c831468a41852082902),(327,p 0x3ab96b51525281293911cc5162106)] ?_
  decide +kernel

theorem step28064 : Forces 15 137 13 [1,6,10,0,9,0,4,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28065 : Forces 15 137 13 [1,6,10,12,9,0,4,0,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28066 : Forces 15 137 13 [1,6,10,0,9,12,4,0,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step28067 : Forces 15 137 13 [1,6,10,0,9,0,4,12,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step28068 : Forces 15 137 13 [1,6,10,0,9,0,4,0,11,8,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28069 : Forces 15 137 13 [1,6,10,0,9,0,4,0,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16282 : Forces 15 137 12 [1,6,10,0,9,0,4,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step28064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28065⟩, True.intro⟩, step28066⟩, True.intro⟩, step28067⟩, True.intro⟩, True.intro⟩, step28068⟩, step28069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16283 : Forces 15 137 12 [1,6,10,0,9,0,4,0,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16284 : Forces 15 137 12 [1,6,10,0,9,0,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7299 : Forces 15 137 11 [1,6,10,0,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16279⟩, True.intro⟩, step16280⟩, True.intro⟩, step16281⟩, step16282⟩, True.intro⟩, step16283⟩, step16284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7300 : Forces 15 137 11 [1,6,0,10,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1d74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7301 : Forces 15 137 11 [1,6,0,0,9,10,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(165,p 0x1d74e5a8eae5a0e290614828f3c718838c2),(83,p 0x1d74e5a8eae5a0e290612828f3c618830c2),(578,p 0x1d74e5a8caa520e250610828f2c518828c2),(83,p 0x7572d6a2a99083891c318818c2),(248,p 0x7572d6a2a89083891c318818c2),(83,p 0x1d2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step7302 : Forces 15 137 11 [1,6,0,0,9,0,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1d74e5a8c96940a49c992628f34518828c2),(164,p 0x1d74e5a8b96940a49c992628f2c518828c2),(328,p 0x1d74e5a8b96940a49c990628f2c518828c2),(328,p 0x1d74e5a8b94940a49c990628d2c518828c2),(327,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step7303 : Forces 15 137 11 [1,6,0,0,9,0,4,0,10,8,0,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x1d74e5a872d25cb41ca92628f34518828c2),(3,p 0x1d74e5a85ad254a41c990628f2c518828c2),(1,p 0x3a5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7304 : Forces 15 137 11 [1,6,0,0,9,0,4,0,0,8,10,0,3,2] [] Required := by
  refine priced 10001 [(90,p 0x1d398b1cc51d5cb41ca92628f34518828c2),(770,p 0x1d398b1cc5195ca41c990628f34518828c2),(135,p 0xe9cc5974c941c88e628b24318818c2),(136,p 0x1cc61544841c78e62891c318818c2)] ?_
  decide +kernel

theorem step7305 : Forces 15 137 11 [1,6,0,0,9,0,4,0,0,8,0,10,3,2] [] Required := by
  refine priced 9999 [(317,p 0xe9cb51d54a41c990628f2c518828c2),(635,p 0xe9cb51754a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2991 : Forces 15 137 10 [1,6,0,0,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7299⟩, step7300⟩, True.intro⟩, step7301⟩, True.intro⟩, step7302⟩, step7303⟩, True.intro⟩, step7304⟩, step7305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7306 : Forces 15 137 11 [1,6,0,0,0,9,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step16285 : Forces 15 137 12 [1,6,10,0,0,9,4,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step16286 : Forces 15 137 12 [1,6,10,11,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(323,p 0xeba72d47572d0714831320a40e51872883942),(645,p 0x1d74b5a8ba64a0e21061e2948),(322,p 0x1d64b5a8aa64a0e21061e2948),(323,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step16287 : Forces 15 137 12 [1,6,10,0,11,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step16288 : Forces 15 137 12 [1,6,10,0,0,9,4,11,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262278c41852082902),(1,p 0xeba72d45ca4a04a4e25262268a41842082102),(2,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step16289 : Forces 15 137 12 [1,6,10,0,0,9,4,0,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(104,p 0xeba72d439692e5a0e29062688e41872083902),(417,p 0xeba72d439692e5a0e29062678e41862083102),(312,p 0xeba5ad42d692a4a0e21061e58841842082102),(209,p 0xeae5ad444841c5922106),(416,p 0xe96b5912107162108)] ?_
  decide +kernel

theorem step16290 : Forces 15 137 12 [1,6,10,0,0,9,4,0,0,8,11,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0xe9cc58e628eae5a0e29062278e41862083102),(667,p 0xe9cc58e628baa520e25062278a41842082102)] ?_
  decide +kernel

theorem step16291 : Forces 15 137 12 [1,6,10,0,0,9,4,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7307 : Forces 15 137 11 [1,6,10,0,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16286⟩, step16287⟩, True.intro⟩, True.intro⟩, step16288⟩, step16289⟩, True.intro⟩, step16290⟩, step16291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7308 : Forces 15 137 11 [1,6,0,10,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x1d74e5a8eae5a0e29062641483c718838c2),(214,p 0x1d74e5a8baa520e29062239482c418820c2),(449,p 0x1d74e5a8baa520e25061e39482c418820c2),(43,p 0x1d74b5a8aa64a0e21061e39482c418820c2),(235,p 0xe96b59544841c294a24318818c2)] ?_
  decide +kernel

theorem step7309 : Forces 15 137 11 [1,6,0,0,10,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(165,p 0x1d74e5a8eae5a0e290614828f3c718838c2),(83,p 0x1d74e5a8eae5a0e290612828f3c618830c2),(578,p 0x1d74e5a8caa520e250610828f2c518828c2),(83,p 0x7572d6a2a99083891c318818c2),(248,p 0x7572d6a2a89083891c318818c2),(83,p 0x1d2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step7310 : Forces 15 137 11 [1,6,0,0,0,9,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(57,p 0x1d74e5a8e96940b49c5a4c4d144718838c2),(142,p 0x1d74e5a8b96940a49c524c44f34518828c2),(369,p 0x1d74e5a8b94940a49c524c44f34518828c2),(142,p 0x1d74e5a8b94940a49c524c44d24418820c2),(114,p 0x1d74e5a8b94940949c4a4c44d24418820c2),(142,p 0x1d74d5a8b94940949c4a4c44d24418820c2),(57,p 0xeba5ad45ca4a04a4e3cd24418820c2),(312,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step7311 : Forces 15 137 11 [1,6,0,0,0,9,4,0,10,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d74e5a872d25cb41c520c4cf3c618830c2),(435,p 0x1d74d5a85ad254a41c4a0c3cf2c418820c2),(434,p 0x1d2d6b22420e2c91c318818c2)] ?_
  decide +kernel

theorem step7312 : Forces 15 137 11 [1,6,0,0,0,9,4,0,0,8,10,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b1cc51d5cb41c520c44f34518828c2),(5,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0x1d398b1cc51754a41c4a0c44d2c418820c2)] ?_
  decide +kernel

theorem step7313 : Forces 15 137 11 [1,6,0,0,0,9,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 11 13 13 ?_
  decide +kernel

theorem step2992 : Forces 15 137 10 [1,6,0,0,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7307⟩, step7308⟩, step7309⟩, True.intro⟩, True.intro⟩, step7310⟩, step7311⟩, True.intro⟩, step7312⟩, step7313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2993 : Forces 15 137 10 [1,6,0,0,0,0,4,9,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3ae9cb5172d2814939544f2c518828c2),(476,p 0x3ae9cb5172d2814939344f2c518828c2),(238,p 0x74b5aca92940f2c91c318818c2),(239,p 0x1d2d6b12948f2c91c318818c2)] ?_
  decide +kernel

theorem step7314 : Forces 15 137 11 [1,6,0,0,0,0,4,0,9,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step7315 : Forces 15 137 11 [1,6,10,0,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step7316 : Forces 15 137 11 [1,6,0,10,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d74e5a85ad254a41c99e39482c518828c2),(1,p 0x1d74c5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step16292 : Forces 15 137 12 [1,6,0,0,10,0,4,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16293 : Forces 15 137 12 [1,6,11,0,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step16294 : Forces 15 137 12 [1,6,0,11,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xeba72d431692e520e4c8314398834518828c2),(527,p 0xeba6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step16295 : Forces 15 137 12 [1,6,0,0,10,11,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xeba72d439692e5a0e290612828f3c718838c2),(1,p 0xeba72d439692e520e290612828f34518828c2),(1,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step16296 : Forces 15 137 12 [1,6,0,0,10,0,4,11,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xeba72d4316916b40b59ca92628f2c518828c2),(476,p 0x3ae9ab50b5a4990628d2c518828c2),(477,p 0x1d2d6b0e630b1c318818c2)] ?_
  decide +kernel

theorem step16297 : Forces 15 137 12 [1,6,0,0,10,0,4,0,9,8,11,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873125cb41cb9462913c618830c2),(218,p 0xe9cc58e62873125ca41c990628f34518828c2),(217,p 0xe9cc58e62873125ca41c990628f2c518828c2),(218,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16298 : Forces 15 137 12 [1,6,0,0,10,0,4,0,9,8,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a86ad254a41c990628f2c518828c2),(476,p 0x74e5a85ad254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7317 : Forces 15 137 11 [1,6,0,0,10,0,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16293⟩, step16294⟩, True.intro⟩, step16295⟩, True.intro⟩, step16296⟩, True.intro⟩, True.intro⟩, step16297⟩, step16298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7318 : Forces 15 137 11 [1,6,0,0,0,10,4,0,9,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d74e5a872d25cb41c520c4cf3c618830c2),(435,p 0x1d74d5a85ad254a41c4a0c3cf2c418820c2),(434,p 0x1d2d6b22420e2c91c318818c2)] ?_
  decide +kernel

theorem step7319 : Forces 15 137 11 [1,6,0,0,0,0,4,10,9,8,0,0,3,2] [] Required := by
  refine priced 9996 [(31,p 0x1d74e5a872d22d6816b3975513c718838c2),(204,p 0x1d74e5a872d22d6816b3954cf3c518828c2),(541,p 0x75d396a16b49344f2c518828c2),(259,p 0x75d2d6a16b4913cb24418820c2),(55,p 0xe96b58f34924318818c2),(8,p 0xe96b58f2c924318818c2),(188,p 0xe96b58f2c91c318818c2),(47,p 0x18c6)] ?_
  decide +kernel

theorem step7320 : Forces 15 137 11 [1,6,0,0,0,0,4,0,9,8,10,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0x1d398b1cc50e624b9683974cf34518828c2),(87,p 0x1d398b1cc50e624b94839344f34518828c2),(431,p 0x1d398b1cc50c624b94839344f34518828c2),(172,p 0x1d398b1cc50c624b94839344f2c518828c2),(86,p 0x1d398b1cc50c624a9483933cd2c418820c2),(431,p 0x631818c6)] ?_
  decide +kernel

theorem step7321 : Forces 15 137 11 [1,6,0,0,0,0,4,0,9,8,0,10,3,2] [] Required := by
  refine priced 9997 [(92,p 0xe9cb50e5a4b94839544f34518828c2),(91,p 0xe9cb50d5a4a94839544f2c518828c2),(734,p 0xe9cb50c5a4a94839344f2c518828c2),(459,p 0xb5ac890838f2c91c318818c2),(275,p 0x1121071e59218c6)] ?_
  decide +kernel

theorem step2994 : Forces 15 137 10 [1,6,0,0,0,0,4,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7315⟩, step7316⟩, step7317⟩, step7318⟩, True.intro⟩, step7319⟩, True.intro⟩, True.intro⟩, step7320⟩, step7321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2995 : Forces 15 137 10 [1,6,0,0,0,0,4,0,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a32b94839344f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step2996 : Forces 15 137 10 [1,6,0,0,0,0,4,0,0,8,0,9,3,2] [] Required := by
  refine priced 10004 [(781,p 0x1d396a32a94839344f2c518828c2),(157,p 0x1d396a32a94839344f2c418820c2),(624,p 0x2d6b2a890838f2c91c318818c2),(313,p 0x4c84206962108)] ?_
  decide +kernel

theorem step1652 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step2988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2989⟩, step2990⟩, step2991⟩, step2992⟩, True.intro⟩, step2993⟩, step2994⟩, True.intro⟩, step2995⟩, step2996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1653 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(172,p 0x74e62cebab9683954cf3c618830c2),(173,p 0x74e62ceb2b94839344f34518828c2),(345,p 0x74e62ceaeb94839344f2c518828c2),(344,p 0x74e62cbae99283913cb24418820c2),(173,p 0x74e62cbae99283913cb24318818c2)] ?_
  decide +kernel

theorem step1654 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(62,p 0x3aebaa94839344f2c518828c2),(185,p 0x3aeb2a94839344f2c518828c2),(494,p 0x3aeaea94839344f2c518828c2),(185,p 0x3aeaea94839344f2c418820c2),(93,p 0x3abaa99283913cb24418820c2),(92,p 0x3abaa99283913cb24318818c2),(370,p 0x2eaaa890838f2c91c318818c2)] ?_
  decide +kernel

end Pure15L137
