import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2072 : Forces 15 137 10 [1,3,0,0,0,0,7,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32b94839344f34518828c2),(2,p 0x75d2d6a2ea9283913cd24418820c2),(2,p 0x1d2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

theorem step4207 : Forces 15 137 11 [1,3,9,0,0,0,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step4208 : Forces 15 137 11 [1,3,9,10,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(828,p 0x1d74e5a8cae520e4d11ca40c51852882942),(32,p 0x3ae9cb51554841c89a2948),(127,p 0xeae5ad455521071e314a),(32,p 0xeae5ad455321071e314a),(159,p 0x3a5ad655321071e314a),(160,p 0x3a5ad655321071e294a)] ?_
  decide +kernel

theorem step9300 : Forces 15 137 12 [1,3,9,0,10,0,7,0,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step9301 : Forces 15 137 12 [1,3,9,11,10,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step9302 : Forces 15 137 12 [1,3,9,0,10,11,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(385,p 0xeba72d4657290714830941478c41862083102),(384,p 0xeba72d4657290712830841478c41852082902),(769,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step9303 : Forces 15 137 12 [1,3,9,0,10,0,7,11,0,5,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d45ca4a0524e4c831468a41852082902),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step9304 : Forces 15 137 12 [1,3,9,0,10,0,7,0,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step9305 : Forces 15 137 12 [1,3,9,0,10,0,7,0,0,5,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e4c831478c41852082902),(434,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step9306 : Forces 15 137 12 [1,3,9,0,10,0,7,0,0,5,0,11,6,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8caa520e44831468a41852082902),(434,p 0xb5acaa6420e3c63142908),(435,p 0xb5acaa2420e3c63142908),(435,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step4209 : Forces 15 137 11 [1,3,9,0,10,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9301⟩, True.intro⟩, step9302⟩, True.intro⟩, step9303⟩, step9304⟩, True.intro⟩, step9305⟩, step9306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4210 : Forces 15 137 11 [1,3,9,0,0,10,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0x1d74e5a8cae520e29062278c41862083102),(286,p 0x1d64b5a8aa6420e21061a48841842082102),(572,p 0xeae5ad455121071a2108),(571,p 0xdae5ad45512107162108),(286,p 0x32b96b5152108162108)] ?_
  decide +kernel

theorem step4211 : Forces 15 137 11 [1,3,9,0,0,0,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b94940a49c9a268a41852082902),(1,p 0xc96b58a4a47962108)] ?_
  decide +kernel

theorem step4212 : Forces 15 137 11 [1,3,9,0,0,0,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 9997 [(545,p 0x1d74e5a872d25cb41caa278c41862083102),(182,p 0x1d74e5a862d25ca41c9a268a41852082902),(182,p 0xeae5ad44c841c7962108),(1091,p 0x18c6084206962108)] ?_
  decide +kernel

theorem step4213 : Forces 15 137 11 [1,3,9,0,0,0,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(820,p 0x1d398b1cc5195ca41c9a278c41852082902),(164,p 0x3a6b1655321071e6922106),(164,p 0x1cc61544841c7962108),(491,p 0x18c61544841c7962108)] ?_
  decide +kernel

theorem step4214 : Forces 15 137 11 [1,3,9,0,0,0,7,0,0,5,0,10,6,2] [] Required := by
  refine priced 10001 [(889,p 0xe9cb51754a41c99e78a41852082902),(444,p 0xc96b5154c841c79a2108),(223,p 0x16b5954c841c79a2108),(444,p 0x16b59544841c7962108)] ?_
  decide +kernel

theorem step2073 : Forces 15 137 10 [1,3,9,0,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4208⟩, step4209⟩, step4210⟩, True.intro⟩, step4211⟩, step4212⟩, True.intro⟩, step4213⟩, step4214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2074 : Forces 15 137 10 [1,3,0,9,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x3ae9cb51754a41ca9e39482c518828c2)] ?_
  decide +kernel

theorem step4215 : Forces 15 137 11 [1,3,0,0,9,0,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9307 : Forces 15 137 12 [1,3,10,0,9,0,7,0,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step9308 : Forces 15 137 12 [1,3,10,11,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step9309 : Forces 15 137 12 [1,3,10,0,9,11,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(385,p 0xeba72d4657290714830941478c41862083102),(384,p 0xeba72d4657290712830841478c41852082902),(769,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step9310 : Forces 15 137 12 [1,3,10,0,9,0,7,11,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d45cb4a0524e54831478a41852082902),(333,p 0xeba72d45ca4a0524e44831468a41852082902),(333,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step18181 : Forces 15 137 13 [1,3,10,0,9,0,7,0,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step18182 : Forces 15 137 13 [1,3,10,12,9,0,7,0,11,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step18183 : Forces 15 137 13 [1,3,10,0,9,12,7,0,11,5,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a1cb4972d0714830a41478e41872083902),(1,p 0xeae5ad44c841c2108),(1,p 0x1d5cb5a84210),(1,p 0x74b5ac4210)] ?_
  decide +kernel

theorem step18184 : Forces 15 137 13 [1,3,10,0,9,0,7,12,11,5,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x3ae9cb50c5a45ad054831478a41852082902),(1,p 0x18c6063182108)] ?_
  decide +kernel

theorem step18185 : Forces 15 137 13 [1,3,10,0,9,0,7,0,11,5,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step18186 : Forces 15 137 13 [1,3,10,0,9,0,7,0,11,5,0,12,6,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e4c831478a41852082902),(455,p 0xb5ac99083873182108),(454,p 0x2d6b1084073182108)] ?_
  decide +kernel

theorem step9311 : Forces 15 137 12 [1,3,10,0,9,0,7,0,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step18181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18182⟩, True.intro⟩, step18183⟩, True.intro⟩, step18184⟩, True.intro⟩, True.intro⟩, step18185⟩, step18186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9312 : Forces 15 137 12 [1,3,10,0,9,0,7,0,0,5,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e4c831478c41852082902),(434,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step9313 : Forces 15 137 12 [1,3,10,0,9,0,7,0,0,5,0,11,6,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8caa520e44831468a41852082902),(434,p 0xb5acaa6420e3c63142908),(435,p 0xb5acaa2420e3c63142908),(435,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step4216 : Forces 15 137 11 [1,3,10,0,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9308⟩, True.intro⟩, step9309⟩, True.intro⟩, step9310⟩, step9311⟩, True.intro⟩, step9312⟩, step9313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4217 : Forces 15 137 11 [1,3,0,10,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step4218 : Forces 15 137 11 [1,3,0,0,9,10,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9997 [(170,p 0x1d74e5a8eb25a0e29061482913c718838c2),(512,p 0x1d74e5a8cae520e250610828f34518828c2),(113,p 0x1d74e5a8baa520e250610828f2c418820c2),(57,p 0xeb25ad4553210710830b1c318818c2),(57,p 0x7592d6a2a89083891c318818c2),(57,p 0x7572d6a2a89083891c318818c2),(341,p 0x1d2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step4219 : Forces 15 137 11 [1,3,0,0,9,0,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(294,p 0x1d74e5a8c96940a49ca90628f34518828c2),(294,p 0x1d74e5a8b96940a49c990628f2c518828c2),(294,p 0x1d74e5a8b94940a49c990628d2c518828c2),(589,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9314 : Forces 15 137 12 [1,3,0,0,9,0,7,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9315 : Forces 15 137 12 [1,3,11,0,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step9316 : Forces 15 137 12 [1,3,0,11,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9317 : Forces 15 137 12 [1,3,0,0,9,11,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 10004 [(155,p 0xeba72d439692e5a0e29061282913c718838c2),(388,p 0xeba72d439692e5a0e290612828f34618830c2),(155,p 0xeba72d439692e520e290612828f34618830c2),(310,p 0x74b5ac99083891c318818c2),(77,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step9318 : Forces 15 137 12 [1,3,0,0,9,0,7,11,10,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0990628f34518828c2),(1,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step9319 : Forces 15 137 12 [1,3,0,0,9,0,7,0,10,5,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step9320 : Forces 15 137 12 [1,3,0,0,9,0,7,0,10,5,0,11,6,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step4220 : Forces 15 137 11 [1,3,0,0,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9315⟩, step9316⟩, True.intro⟩, step9317⟩, True.intro⟩, step9318⟩, True.intro⟩, True.intro⟩, step9319⟩, step9320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4221 : Forces 15 137 11 [1,3,0,0,9,0,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(62,p 0x1d398b1cc51d5cb41ca94628f3c718838c2),(247,p 0x1d398b1cc5195ca41c990628f34518828c2),(617,p 0x1d398b1cc5195ca41c990628f2c518828c2),(123,p 0xe98c59544841c78e62891c318818c2),(124,p 0x63184d121071e318a1c318818c2)] ?_
  decide +kernel

theorem step4222 : Forces 15 137 11 [1,3,0,0,9,0,7,0,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb51954a41c990628f2c518828c2),(834,p 0xb96b5154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2075 : Forces 15 137 10 [1,3,0,0,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4216⟩, step4217⟩, True.intro⟩, step4218⟩, True.intro⟩, step4219⟩, step4220⟩, True.intro⟩, step4221⟩, step4222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4223 : Forces 15 137 11 [1,3,0,0,0,9,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4224 : Forces 15 137 11 [1,3,10,0,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0x1d74e5a8cae520e29062278c41862083102),(286,p 0x1d64b5a8aa6420e21061a48841842082102),(572,p 0xeae5ad455121071a2108),(571,p 0xdae5ad45512107162108),(286,p 0x32b96b5152108162108)] ?_
  decide +kernel

theorem step4225 : Forces 15 137 11 [1,3,0,10,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(64,p 0x1d74e5a8eae5a0e29062641483c718838c2),(191,p 0x1d74e5a8cae520e290622394834518828c2),(573,p 0x1d74e5a8caa520e29062239482c518828c2),(64,p 0x1d74e5a8baa520e25061e39482c518828c2),(63,p 0x1d64b5a8aa6420e21061a294824418820c2),(255,p 0x3ab96b51544841c294a24318818c2)] ?_
  decide +kernel

theorem step4226 : Forces 15 137 11 [1,3,0,0,10,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9997 [(170,p 0x1d74e5a8eb25a0e29061482913c718838c2),(512,p 0x1d74e5a8cae520e250610828f34518828c2),(113,p 0x1d74e5a8baa520e250610828f2c418820c2),(57,p 0xeb25ad4553210710830b1c318818c2),(57,p 0x7592d6a2a89083891c318818c2),(57,p 0x7572d6a2a89083891c318818c2),(341,p 0x1d2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step4227 : Forces 15 137 11 [1,3,0,0,0,9,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1d74e5a8b96940a49c524c44f2c518828c2),(238,p 0x1d74e5a8b94940a49c4a4c44f2c518828c2),(238,p 0x1d5cb5a852522c91c318818c2),(239,p 0x74b5ac52522c91c318818c2)] ?_
  decide +kernel

theorem step4228 : Forces 15 137 11 [1,3,0,0,0,9,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x1d74e5a862d25ca41c520c44f34518828c2),(217,p 0x74b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step4229 : Forces 15 137 11 [1,3,0,0,0,9,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(122,p 0x1d398b1cc51d64b41c5a0c4cf34618830c2),(671,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(152,p 0x1d398b1cc51754941c420c3cb24418820c2),(31,p 0xe630aa2420e3491c318818c2),(244,p 0xc6309a2420e2c91c318818c2)] ?_
  decide +kernel

theorem step4230 : Forces 15 137 11 [1,3,0,0,0,9,7,0,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step2076 : Forces 15 137 10 [1,3,0,0,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4224⟩, step4225⟩, step4226⟩, True.intro⟩, True.intro⟩, step4227⟩, step4228⟩, True.intro⟩, step4229⟩, step4230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2077 : Forces 15 137 10 [1,3,0,0,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb5192d2814939544f2c518828c2),(309,p 0x3ae9cb5172d2814939544f2c518828c2),(124,p 0x3ae9cb517292814939544f2c518828c2),(123,p 0x3ae9cb517292814939544d2c518828c2),(309,p 0x3ae9cb517292814939344d2c518828c2),(61,p 0x3ac96b51529281293913cb24418820c2),(62,p 0x1d5cb5a8a92940f3491c318818c2),(124,p 0x7572d6a14948f2c91c318818c2),(61,p 0x398c14948f2c91c318818c2)] ?_
  decide +kernel

theorem step4231 : Forces 15 137 11 [1,3,0,0,0,0,7,0,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step4232 : Forces 15 137 11 [1,3,10,0,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step4233 : Forces 15 137 11 [1,3,0,10,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 51 [(1,p 0x1d74e5a862d25ca41caa239482c518828c2),(2,p 0x1d74e5a862d254a41caa239482c518828c2),(1,p 0x1d74e5a862d254a41ca9e39482c518828c2),(1,p 0x1d74d5a85ad254a41c99e39482c518828c2),(1,p 0xeae5ad44c841c79a294824418820c2)] ?_
  decide +kernel

theorem step9321 : Forces 15 137 12 [1,3,0,0,10,0,7,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9322 : Forces 15 137 12 [1,3,11,0,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step9323 : Forces 15 137 12 [1,3,0,11,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9324 : Forces 15 137 12 [1,3,0,0,10,11,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 10004 [(155,p 0xeba72d439692e5a0e29061282913c718838c2),(388,p 0xeba72d439692e5a0e290612828f34618830c2),(155,p 0xeba72d439692e520e290612828f34618830c2),(310,p 0x74b5ac99083891c318818c2),(77,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step9325 : Forces 15 137 12 [1,3,0,0,10,0,7,11,9,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0990628f34518828c2),(1,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step9326 : Forces 15 137 12 [1,3,0,0,10,0,7,0,9,5,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step9327 : Forces 15 137 12 [1,3,0,0,10,0,7,0,9,5,0,11,6,2] [] Required := by
  refine priced 9999 [(233,p 0x74e5a872d25ca41ca90628f34518828c2),(697,p 0x74e5a862d254a41ca90628f2c518828c2),(465,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step4234 : Forces 15 137 11 [1,3,0,0,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9322⟩, step9323⟩, True.intro⟩, step9324⟩, True.intro⟩, step9325⟩, True.intro⟩, True.intro⟩, step9326⟩, step9327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4235 : Forces 15 137 11 [1,3,0,0,0,10,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x1d74e5a862d25ca41c520c44f34518828c2),(217,p 0x74b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step4236 : Forces 15 137 11 [1,3,0,0,0,0,7,10,9,5,0,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0xeba72d4316916b41544f2c518828c2),(123,p 0x7592d6a16b4913cb24418820c2),(124,p 0x3ac96b5113cb24418820c2),(123,p 0x3ac96b50f34b24418820c2),(247,p 0x3ab96b50f34b1c318818c2),(123,p 0xe96b58f2cb1c318818c2)] ?_
  decide +kernel

theorem step4237 : Forces 15 137 11 [1,3,0,0,0,0,7,0,9,5,10,0,6,2] [] Required := by
  refine priced 9995 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(312,p 0x1d398b1cc50c624b94839344f2c518828c2),(625,p 0x631818c6)] ?_
  decide +kernel

theorem step4238 : Forces 15 137 11 [1,3,0,0,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine priced 9999 [(159,p 0xe9cb50d5a4b94839544f2c518828c2),(635,p 0xe9cb50c5a4a94839544f2c518828c2),(158,p 0xe9cb50c5a4a94839344f2c518828c2),(159,p 0x2d6b10840f2c91c318818c2),(318,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2078 : Forces 15 137 10 [1,3,0,0,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4232⟩, step4233⟩, step4234⟩, step4235⟩, True.intro⟩, step4236⟩, True.intro⟩, True.intro⟩, step4237⟩, step4238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2079 : Forces 15 137 10 [1,3,0,0,0,0,7,0,0,5,9,0,6,2] [] Required := by
  refine priced 10002 [(215,p 0x3a7316398a32b96839344f34518828c2),(430,p 0x3a7316398a32b94839344f34518828c2),(215,p 0x3a7316398a32b94839344f2c518828c2),(108,p 0x3a7316398a3299283913cb24418820c2),(215,p 0x318c2a890838f2c91c318818c2),(107,p 0x63184d121071e294a1c318818c2)] ?_
  decide +kernel

theorem step2080 : Forces 15 137 10 [1,3,0,0,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine priced 10001 [(130,p 0x1d396a32a94839544f2c518828c2),(653,p 0x1d396a32a94839344f2c518828c2),(43,p 0x1d396a32a94839344f2c418820c2),(131,p 0x1d396a2ea9483933cf2c418820c2),(43,p 0x1d396a2ea9483913cd2c418820c2),(130,p 0x2d6b2a990838f3491c318818c2),(44,p 0x2d6b2a890838f3491c318818c2),(304,p 0x2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1386 : Forces 15 137 9 [1,3,0,0,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step2072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2073⟩, step2074⟩, step2075⟩, step2076⟩, True.intro⟩, step2077⟩, step2078⟩, True.intro⟩, step2079⟩, step2080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step845 : Forces 15 137 8 [1,3,0,0,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1386
  decide +kernel

end Pure15L137
