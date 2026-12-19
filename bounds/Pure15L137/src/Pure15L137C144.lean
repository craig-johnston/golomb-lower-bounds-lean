import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5402 : Forces 15 137 11 [1,3,0,0,9,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12325 : Forces 15 137 12 [1,3,10,0,9,0,6,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step12326 : Forces 15 137 12 [1,3,10,11,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step12327 : Forces 15 137 12 [1,3,10,0,9,11,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 5001 [(222,p 0xeba72d47572d0714830941488e41872083902),(56,p 0xeba72d45d5290712830841478c41852082902),(611,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step12328 : Forces 15 137 12 [1,3,10,0,9,0,6,11,0,8,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xeba72d45cb4a0524e4c831478a41852082902),(1,p 0xeba6ad45ca4a0524e4c831468a41852082902),(1,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step22530 : Forces 15 137 13 [1,3,10,0,9,0,6,0,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22531 : Forces 15 137 13 [1,3,10,12,9,0,6,0,11,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22532 : Forces 15 137 13 [1,3,10,0,9,12,6,0,11,8,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x75d396a1cb4972d0714830a41488e41872083902),(1053,p 0xeae5ad444841c2108),(526,p 0x325ad6)] ?_
  decide +kernel

theorem step39361 : Forces 15 137 16 [1,3,10,0,9,0,6,12,11,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39362 : Forces 15 137 16 [1,3,10,15,9,0,6,12,11,8,0,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step41128 : Forces 15 137 17 [1,3,10,0,9,15,6,12,11,8,0,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a078c41852082902),(2,p 0x3ae96b50b5a468841842082102),(2,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step41129 : Forces 15 137 17 [1,3,10,16,9,15,6,12,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step41130 : Forces 15 137 17 [1,3,10,0,9,15,6,12,11,8,16,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step41131 : Forces 15 137 17 [1,3,10,0,9,15,6,12,11,8,0,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39363 : Forces 15 137 16 [1,3,10,0,9,15,6,12,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step41128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41130⟩, step41131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39364 : Forces 15 137 16 [1,3,10,0,9,0,6,12,11,8,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step39365 : Forces 15 137 16 [1,3,10,0,9,0,6,12,11,8,0,15,5,2] [] Required := by
  refine priced 10002 [(645,p 0xe9cb50b5a45ad04c831468a41852082902),(323,p 0x74c5a85ad244831468a41852082902),(1290,p 0x16b5873182108)] ?_
  decide +kernel

theorem step36607 : Forces 15 137 15 [1,3,10,0,9,0,6,12,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step39361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39362⟩, True.intro⟩, step39363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39364⟩, step39365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31402 : Forces 15 137 14 [1,3,10,0,9,0,6,12,11,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36607
  decide +kernel

theorem step22533 : Forces 15 137 13 [1,3,10,0,9,0,6,12,11,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31402
  decide +kernel

theorem step22534 : Forces 15 137 13 [1,3,10,0,9,0,6,0,11,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22535 : Forces 15 137 13 [1,3,10,0,9,0,6,0,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12329 : Forces 15 137 12 [1,3,10,0,9,0,6,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22531⟩, True.intro⟩, step22532⟩, True.intro⟩, step22533⟩, True.intro⟩, True.intro⟩, step22534⟩, step22535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12330 : Forces 15 137 12 [1,3,10,0,9,0,6,0,0,8,11,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xe9cc58e628cae520e4c831478c41852082902),(454,p 0xe9cc58e628cae520e4c831478a41852082902),(455,p 0xd630aa2420e3c63142108)] ?_
  decide +kernel

theorem step12331 : Forces 15 137 12 [1,3,10,0,9,0,6,0,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac99084063182108)] ?_
  decide +kernel

theorem step5403 : Forces 15 137 11 [1,3,10,0,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12326⟩, True.intro⟩, step12327⟩, True.intro⟩, step12328⟩, step12329⟩, True.intro⟩, step12330⟩, step12331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5404 : Forces 15 137 11 [1,3,0,10,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step5405 : Forces 15 137 11 [1,3,0,0,9,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(167,p 0x1d74e5a8eae5a0e29061482913c718838c2),(166,p 0x1d74e5a8cae520e290612828f2c518828c2),(334,p 0x1d74e5a8caa520e250610828f2c518828c2),(166,p 0x1d74e5a8baa520e250610828f2c518828c2),(500,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step5406 : Forces 15 137 11 [1,3,0,0,9,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step12332 : Forces 15 137 12 [1,3,0,0,9,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22536 : Forces 15 137 13 [1,3,11,0,9,0,6,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22537 : Forces 15 137 13 [1,3,11,12,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22538 : Forces 15 137 13 [1,3,11,0,9,12,6,0,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step22539 : Forces 15 137 13 [1,3,11,0,9,0,6,12,10,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22540 : Forces 15 137 13 [1,3,11,0,9,0,6,0,10,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22541 : Forces 15 137 13 [1,3,11,0,9,0,6,0,10,8,0,12,5,2] [] Required := by
  refine priced 9999 [(714,p 0x3a72d42d692a520e44731468a41852082902),(1429,p 0xb5ac89083873182108),(714,p 0x2d6b1084073182108),(1429,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step12333 : Forces 15 137 12 [1,3,11,0,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22537⟩, True.intro⟩, step22538⟩, True.intro⟩, step22539⟩, True.intro⟩, True.intro⟩, step22540⟩, step22541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12334 : Forces 15 137 12 [1,3,0,11,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step12335 : Forces 15 137 12 [1,3,0,0,9,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step12336 : Forces 15 137 12 [1,3,0,0,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x75d396a18b48b5a0a92628f2c518828c2),(555,p 0x75d396a16b48b5a0990628f2c518828c2),(139,p 0x3ae98b50b5a4990628d2c518828c2),(417,p 0x1d2d6b0e63091c318818c2)] ?_
  decide +kernel

theorem step12337 : Forces 15 137 12 [1,3,0,0,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12338 : Forces 15 137 12 [1,3,0,0,9,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5407 : Forces 15 137 11 [1,3,0,0,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12333⟩, step12334⟩, True.intro⟩, step12335⟩, True.intro⟩, step12336⟩, True.intro⟩, True.intro⟩, step12337⟩, step12338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5408 : Forces 15 137 11 [1,3,0,0,9,0,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step5409 : Forces 15 137 11 [1,3,0,0,9,0,6,0,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2412 : Forces 15 137 10 [1,3,0,0,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5403⟩, step5404⟩, True.intro⟩, step5405⟩, True.intro⟩, step5406⟩, step5407⟩, True.intro⟩, step5408⟩, step5409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5410 : Forces 15 137 11 [1,3,0,0,0,9,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5411 : Forces 15 137 11 [1,3,10,0,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5932108162108)] ?_
  decide +kernel

theorem step12339 : Forces 15 137 12 [1,3,0,10,0,9,6,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12340 : Forces 15 137 12 [1,3,11,10,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12341 : Forces 15 137 12 [1,3,0,10,11,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0xeba72d47572d0714830a4144a083c718838c2),(72,p 0x75d396a32b948389418420a3c718838c2),(500,p 0x75d396a32b948389418420a34518828c2),(71,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step12342 : Forces 15 137 12 [1,3,0,10,0,9,6,11,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0xeba72d45cb4a0524e29262239482c518828c2),(158,p 0xeba72d45ca4a0524e29262239482c518828c2),(477,p 0xeba72d45ca4a0524e25262239482c518828c2),(317,p 0xeba62d45ca4a0524e25261e314824418820c2),(159,p 0x7592d6a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step22542 : Forces 15 137 13 [1,3,0,10,0,9,6,0,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22543 : Forces 15 137 13 [1,3,12,10,0,9,6,0,11,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22544 : Forces 15 137 13 [1,3,0,10,12,9,6,0,11,8,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22545 : Forces 15 137 13 [1,3,0,10,0,9,6,12,11,8,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d42d692239482c518828c2),(666,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22546 : Forces 15 137 13 [1,3,0,10,0,9,6,0,11,8,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22547 : Forces 15 137 13 [1,3,0,10,0,9,6,0,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12343 : Forces 15 137 12 [1,3,0,10,0,9,6,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22543⟩, True.intro⟩, step22544⟩, True.intro⟩, True.intro⟩, step22545⟩, True.intro⟩, True.intro⟩, step22546⟩, step22547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12344 : Forces 15 137 12 [1,3,0,10,0,9,6,0,0,8,11,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22548 : Forces 15 137 13 [1,3,0,10,0,9,6,0,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22549 : Forces 15 137 13 [1,3,12,10,0,9,6,0,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22550 : Forces 15 137 13 [1,3,0,10,12,9,6,0,0,8,0,11,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d4757290714830941442083c618830c2),(217,p 0x1d396a32b948389418420a34518828c2),(218,p 0x1d396a2ea948389418420a34518828c2)] ?_
  decide +kernel

theorem step22551 : Forces 15 137 13 [1,3,0,10,0,9,6,12,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step31403 : Forces 15 137 14 [1,3,0,10,0,9,6,0,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31404 : Forces 15 137 14 [1,3,13,10,0,9,6,0,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31405 : Forces 15 137 14 [1,3,0,10,13,9,6,0,12,8,0,11,5,2] [] Required := by
  refine priced 9998 [(145,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(580,p 0xe9cb50c5a4a948389418420a2c518828c2),(289,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step31406 : Forces 15 137 14 [1,3,0,10,0,9,6,13,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(784,p 0x3a72d42d692239482c518828c2),(392,p 0x3a62d42d691e314824418820c2),(197,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step31407 : Forces 15 137 14 [1,3,0,10,0,9,6,0,12,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22552 : Forces 15 137 13 [1,3,0,10,0,9,6,0,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step31403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31404⟩, True.intro⟩, step31405⟩, True.intro⟩, True.intro⟩, step31406⟩, True.intro⟩, True.intro⟩, step31407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22553 : Forces 15 137 13 [1,3,0,10,0,9,6,0,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12345 : Forces 15 137 12 [1,3,0,10,0,9,6,0,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step22548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22549⟩, True.intro⟩, step22550⟩, True.intro⟩, True.intro⟩, step22551⟩, step22552⟩, True.intro⟩, step22553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5412 : Forces 15 137 11 [1,3,0,10,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12340⟩, True.intro⟩, step12341⟩, True.intro⟩, True.intro⟩, step12342⟩, step12343⟩, True.intro⟩, step12344⟩, step12345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5413 : Forces 15 137 11 [1,3,0,0,10,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(167,p 0x1d74e5a8eae5a0e29061482913c718838c2),(166,p 0x1d74e5a8cae520e290612828f2c518828c2),(334,p 0x1d74e5a8caa520e250610828f2c518828c2),(166,p 0x1d74e5a8baa520e250610828f2c518828c2),(500,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step5414 : Forces 15 137 11 [1,3,0,0,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c524c44f2c518828c2),(477,p 0x74b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step12346 : Forces 15 137 12 [1,3,0,0,0,9,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step12347 : Forces 15 137 12 [1,3,11,0,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step22554 : Forces 15 137 13 [1,3,0,11,0,9,6,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22555 : Forces 15 137 13 [1,3,12,11,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22556 : Forces 15 137 13 [1,3,0,11,12,9,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22557 : Forces 15 137 13 [1,3,0,11,0,9,6,12,10,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22558 : Forces 15 137 13 [1,3,0,11,0,9,6,0,10,8,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step31408 : Forces 15 137 14 [1,3,0,11,0,9,6,0,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31409 : Forces 15 137 14 [1,3,13,11,0,9,6,0,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31410 : Forces 15 137 14 [1,3,0,11,13,9,6,0,10,8,0,12,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31411 : Forces 15 137 14 [1,3,0,11,0,9,6,13,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31412 : Forces 15 137 14 [1,3,0,11,0,9,6,0,10,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22559 : Forces 15 137 13 [1,3,0,11,0,9,6,0,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step31408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31409⟩, True.intro⟩, step31410⟩, True.intro⟩, True.intro⟩, step31411⟩, True.intro⟩, True.intro⟩, step31412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12348 : Forces 15 137 12 [1,3,0,11,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22555⟩, True.intro⟩, step22556⟩, True.intro⟩, True.intro⟩, step22557⟩, True.intro⟩, True.intro⟩, step22558⟩, step22559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12349 : Forces 15 137 12 [1,3,0,0,11,9,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step12350 : Forces 15 137 12 [1,3,0,0,0,9,6,11,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step12351 : Forces 15 137 12 [1,3,0,0,0,9,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12352 : Forces 15 137 12 [1,3,0,0,0,9,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5415 : Forces 15 137 11 [1,3,0,0,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12347⟩, step12348⟩, step12349⟩, True.intro⟩, True.intro⟩, step12350⟩, True.intro⟩, True.intro⟩, step12351⟩, step12352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12353 : Forces 15 137 12 [1,3,0,0,0,9,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step12354 : Forces 15 137 12 [1,3,11,0,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12355 : Forces 15 137 12 [1,3,0,11,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12356 : Forces 15 137 12 [1,3,0,0,11,9,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 10004 [(115,p 0xe9cc58e628eae5a0e2d061482913c718838c2),(115,p 0xe9cc58e628eae5a0e290612828f3c618830c2),(230,p 0xe9cc58e628cae520e250610828f34518828c2),(345,p 0xe9cc58e628bae520e250610828f2c518828c2),(459,p 0x1d318b2a89083891c318818c2)] ?_
  decide +kernel

theorem step12357 : Forces 15 137 12 [1,3,0,0,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xe9cc58e628c96940b49c524c44f2c518828c2),(625,p 0xe9cc58e628b96940a49c4a4c44f2c518828c2),(89,p 0xe9cc58e628b94940a49c4a4c44d2c418820c2),(447,p 0xd6304a522c91c318818c2)] ?_
  decide +kernel

theorem step12358 : Forces 15 137 12 [1,3,0,0,0,9,6,0,11,8,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12359 : Forces 15 137 12 [1,3,0,0,0,9,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step5416 : Forces 15 137 11 [1,3,0,0,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step12353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12354⟩, step12355⟩, step12356⟩, True.intro⟩, True.intro⟩, step12357⟩, step12358⟩, True.intro⟩, True.intro⟩, step12359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5417 : Forces 15 137 11 [1,3,0,0,0,9,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2413 : Forces 15 137 10 [1,3,0,0,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5411⟩, step5412⟩, step5413⟩, True.intro⟩, True.intro⟩, step5414⟩, step5415⟩, True.intro⟩, step5416⟩, step5417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2414 : Forces 15 137 10 [1,3,0,0,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3ae9cb5172d2814939544f2c518828c2),(476,p 0x3ae9cb5172d2814939344f2c518828c2),(238,p 0x74b5aca92940f2c91c318818c2),(239,p 0x1d2d6b12948f2c91c318818c2)] ?_
  decide +kernel

end Pure15L137
