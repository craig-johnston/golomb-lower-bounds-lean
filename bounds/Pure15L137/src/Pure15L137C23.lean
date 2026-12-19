import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3652 : Forces 15 137 11 [1,3,9,0,0,0,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step3653 : Forces 15 137 11 [1,3,9,10,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(153,p 0x1d74e5a8eae520e5511ca40c51852882942),(267,p 0x1d74e5a8cae520e5511ca40c51852882942),(267,p 0x1d74e5a8baa520e5511ca40a51852882942),(267,p 0x1d74e5a8baa520e4cf1ca40a51852882942),(38,p 0x3ab96b51554841c89a2948),(191,p 0x3a5ad655121071e294a)] ?_
  decide +kernel

theorem step8411 : Forces 15 137 12 [1,3,9,0,10,0,5,0,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step8412 : Forces 15 137 12 [1,3,9,11,10,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step8413 : Forces 15 137 12 [1,3,9,0,10,11,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(333,p 0xeba72d47572d0714830a41488e41872083902),(334,p 0xeba72d45d5290712830841478a41852082902),(1000,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step8414 : Forces 15 137 12 [1,3,9,0,10,0,5,11,0,7,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xeba62d45ca4a0524e44831468a41852082902),(2,p 0xc96b5894a4318c)] ?_
  decide +kernel

theorem step35287 : Forces 15 137 15 [1,3,9,0,10,0,5,0,11,7,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step35288 : Forces 15 137 15 [1,3,9,14,10,0,5,0,11,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step35289 : Forces 15 137 15 [1,3,9,0,10,14,5,0,11,7,0,0,6,2] [] Required := by
  refine priced 10001 [(323,p 0x75d396a1cb4972d0714830a41488e41872083902),(322,p 0x75d396a18b497290712830841478c41852082902),(968,p 0xeae5ad444841c2108)] ?_
  decide +kernel

theorem step38512 : Forces 15 137 16 [1,3,9,0,10,0,5,14,11,7,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38513 : Forces 15 137 16 [1,3,9,15,10,0,5,14,11,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step38514 : Forces 15 137 16 [1,3,9,0,10,15,5,14,11,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step38515 : Forces 15 137 16 [1,3,9,0,10,0,5,14,11,7,15,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc58e62863124c831478a41852082902)] ?_
  decide +kernel

theorem step38516 : Forces 15 137 16 [1,3,9,0,10,0,5,14,11,7,0,15,6,2] [] Required := by
  refine priced 9999 [(833,p 0x74d5a85ad244731458a41852082902),(2500,p 0x16b5873182108),(834,p 0x16b5863182108)] ?_
  decide +kernel

theorem step35290 : Forces 15 137 15 [1,3,9,0,10,0,5,14,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step38512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38513⟩, True.intro⟩, step38514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38515⟩, step38516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35291 : Forces 15 137 15 [1,3,9,0,10,0,5,0,11,7,14,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step35292 : Forces 15 137 15 [1,3,9,0,10,0,5,0,11,7,0,14,6,2] [] Required := by
  refine priced 11 [(1,p 0x3a6ad42d692a520e44731468a41852082902),(1,p 0x5cb5a889083873182108),(1,p 0xb5ac89083873182108)] ?_
  decide +kernel

theorem step28694 : Forces 15 137 14 [1,3,9,0,10,0,5,0,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step35287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35288⟩, True.intro⟩, step35289⟩, True.intro⟩, step35290⟩, True.intro⟩, True.intro⟩, step35291⟩, step35292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17414 : Forces 15 137 13 [1,3,9,0,10,0,5,0,11,7,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28694
  decide +kernel

theorem step8415 : Forces 15 137 12 [1,3,9,0,10,0,5,0,11,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17414
  decide +kernel

theorem step8416 : Forces 15 137 12 [1,3,9,0,10,0,5,0,0,7,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step8417 : Forces 15 137 12 [1,3,9,0,10,0,5,0,0,7,0,11,6,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a8caa520e44831478a41852082902),(476,p 0x74e5a8baa520e44831468a41852082902),(477,p 0xb5acaa6420e3c63142108),(476,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step3654 : Forces 15 137 11 [1,3,9,0,10,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8412⟩, True.intro⟩, step8413⟩, True.intro⟩, step8414⟩, step8415⟩, True.intro⟩, step8416⟩, step8417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3655 : Forces 15 137 11 [1,3,9,0,0,10,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(370,p 0x1d74e5a8eae5a0e29062678e41872083902),(149,p 0x1d74e5a8baa520e25062278a41852082902),(296,p 0x3ab96b51544841c6922106),(370,p 0x3ab96b51544841c5922106),(296,p 0xeae5ad45512107162108),(371,p 0xdae5ad45512107162108),(222,p 0xcae5ad44d12107162108),(370,p 0x325ad64d12107162108)] ?_
  decide +kernel

theorem step3656 : Forces 15 137 11 [1,3,9,0,0,0,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x1d74e5a8b96940a49caa278a41852082902),(334,p 0x1d74e5a8b94940a49caa278a41852082902),(333,p 0x1d74e5a8b94940a49c9a268a41852082902),(333,p 0xeae5ad45494a07962108)] ?_
  decide +kernel

theorem step8418 : Forces 15 137 12 [1,3,9,0,0,0,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step8419 : Forces 15 137 12 [1,3,9,11,0,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 9998 [(263,p 0xeba72d439692e5a0e5511ca40e51862883142),(526,p 0xeba62d42d692a520e4cf18a40a51852882942),(527,p 0x1d64b5a85ad24c941c79a2948),(526,p 0x365ad621081e294a)] ?_
  decide +kernel

theorem step35293 : Forces 15 137 15 [1,3,9,0,11,0,5,0,10,7,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step35294 : Forces 15 137 15 [1,3,9,14,11,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step35295 : Forces 15 137 15 [1,3,9,0,11,14,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step35296 : Forces 15 137 15 [1,3,9,0,11,0,5,14,10,7,0,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x3ae9cb50c5a45ad04c831468a41852082902),(909,p 0x1d64b5a85ad244731458a41842082102),(454,p 0xd96b5873182108),(909,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step35297 : Forces 15 137 15 [1,3,9,0,11,0,5,0,10,7,14,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step35298 : Forces 15 137 15 [1,3,9,0,11,0,5,0,10,7,0,14,6,2] [] Required := by
  refine priced 11 [(1,p 0x3a6ad42d692a520e44731468a41852082902),(1,p 0x5cb5a889083873182108),(1,p 0xb5ac89083873182108)] ?_
  decide +kernel

theorem step28695 : Forces 15 137 14 [1,3,9,0,11,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step35293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35294⟩, True.intro⟩, step35295⟩, True.intro⟩, step35296⟩, True.intro⟩, True.intro⟩, step35297⟩, step35298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17415 : Forces 15 137 13 [1,3,9,0,11,0,5,0,10,7,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28695
  decide +kernel

theorem step8420 : Forces 15 137 12 [1,3,9,0,11,0,5,0,10,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17415
  decide +kernel

theorem step8421 : Forces 15 137 12 [1,3,9,0,0,11,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0xeba72d439692e5a0e29062678e41872083902),(145,p 0xeba62d42d692a520e25061e58841842082102),(290,p 0xeba62d42d69264a0e21061e58841842082102),(869,p 0xd96b5912107162108)] ?_
  decide +kernel

theorem step8422 : Forces 15 137 12 [1,3,9,0,0,0,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(208,p 0xeba72d4316916b40b59caa268a41852082902),(139,p 0x3ae98b50b5a489e58a41852082902),(1320,p 0x3ac96b50b5a489e58841842082102),(416,p 0x1d64b5a87962108)] ?_
  decide +kernel

theorem step8423 : Forces 15 137 12 [1,3,9,0,0,0,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 9996 [(312,p 0xe9cc58e62873125cb41caa678e41862083102),(157,p 0xe9cc58e62873125cb41caa278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278a41852082902),(156,p 0x3a63164c941c79a48841842082102),(157,p 0x318c)] ?_
  decide +kernel

theorem step8424 : Forces 15 137 12 [1,3,9,0,0,0,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step3657 : Forces 15 137 11 [1,3,9,0,0,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8419⟩, step8420⟩, step8421⟩, True.intro⟩, step8422⟩, True.intro⟩, True.intro⟩, step8423⟩, step8424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3658 : Forces 15 137 11 [1,3,9,0,0,0,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 10003 [(820,p 0x1d398b1cc5195ca41c9a278c41852082902),(164,p 0x3a6b1655321071e6922106),(164,p 0x1cc61544841c7962108),(491,p 0x18c61544841c7962108)] ?_
  decide +kernel

theorem step3659 : Forces 15 137 11 [1,3,9,0,0,0,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(889,p 0xe9cb51754a41c99e78a41852082902),(444,p 0xc96b5154c841c79a2108),(223,p 0x16b5954c841c79a2108),(444,p 0x16b59544841c7962108)] ?_
  decide +kernel

theorem step1891 : Forces 15 137 10 [1,3,9,0,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3653⟩, step3654⟩, step3655⟩, True.intro⟩, step3656⟩, step3657⟩, True.intro⟩, step3658⟩, step3659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1892 : Forces 15 137 10 [1,3,0,9,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x3ae9cb51754a41c99e39482c518828c2),(312,p 0x3ae9ab51754a41c99e39482c518828c2),(313,p 0x3ae9ab51754a41c99e39482c418820c2),(312,p 0x3ae98b51754a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step3660 : Forces 15 137 11 [1,3,0,0,9,0,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8425 : Forces 15 137 12 [1,3,10,0,9,0,5,0,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step8426 : Forces 15 137 12 [1,3,10,11,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step8427 : Forces 15 137 12 [1,3,10,0,9,11,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(333,p 0xeba72d47572d0714830a41488e41872083902),(334,p 0xeba72d45d5290712830841478a41852082902),(1000,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step8428 : Forces 15 137 12 [1,3,10,0,9,0,5,11,0,7,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xeba72d45cb4a0524e4c831478a41852082902),(1,p 0xeba6ad45ca4a0524e4c831468a41852082902),(1,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step17416 : Forces 15 137 13 [1,3,10,0,9,0,5,0,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17417 : Forces 15 137 13 [1,3,10,12,9,0,5,0,11,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17418 : Forces 15 137 13 [1,3,10,0,9,12,5,0,11,7,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17419 : Forces 15 137 13 [1,3,10,0,9,0,5,12,11,7,0,0,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x3ae9ab50b5a45ad04c831468a41852082902),(526,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step17420 : Forces 15 137 13 [1,3,10,0,9,0,5,0,11,7,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17421 : Forces 15 137 13 [1,3,10,0,9,0,5,0,11,7,0,12,6,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step8429 : Forces 15 137 12 [1,3,10,0,9,0,5,0,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step17416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17417⟩, True.intro⟩, step17418⟩, True.intro⟩, step17419⟩, True.intro⟩, True.intro⟩, step17420⟩, step17421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8430 : Forces 15 137 12 [1,3,10,0,9,0,5,0,0,7,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step8431 : Forces 15 137 12 [1,3,10,0,9,0,5,0,0,7,0,11,6,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a8caa520e44831478a41852082902),(476,p 0x74e5a8baa520e44831468a41852082902),(477,p 0xb5acaa6420e3c63142108),(476,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step3661 : Forces 15 137 11 [1,3,10,0,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8426⟩, True.intro⟩, step8427⟩, True.intro⟩, step8428⟩, step8429⟩, True.intro⟩, step8430⟩, step8431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3662 : Forces 15 137 11 [1,3,0,10,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(153,p 0x1d74e5a8eae520e548314398834518828c2),(267,p 0x1d74e5a8cae520e548314398834518828c2),(267,p 0x1d74e5a8baa520e54831439882c518828c2),(267,p 0x1d74e5a8baa520e4c731439882c518828c2),(38,p 0xeae5ad4555210722318a24418820c2),(191,p 0xe96b59544841c398c24318818c2)] ?_
  decide +kernel

theorem step3663 : Forces 15 137 11 [1,3,0,0,9,10,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3664 : Forces 15 137 11 [1,3,0,0,9,0,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x1d74e5a8b96940a49c992628f2c518828c2),(513,p 0x1d74e5a8b94940a49c990628d2c518828c2),(256,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8432 : Forces 15 137 12 [1,3,0,0,9,0,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17422 : Forces 15 137 13 [1,3,11,0,9,0,5,0,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17423 : Forces 15 137 13 [1,3,11,12,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17424 : Forces 15 137 13 [1,3,11,0,9,12,5,0,10,7,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step17425 : Forces 15 137 13 [1,3,11,0,9,0,5,12,10,7,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step17426 : Forces 15 137 13 [1,3,11,0,9,0,5,0,10,7,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17427 : Forces 15 137 13 [1,3,11,0,9,0,5,0,10,7,0,12,6,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e4c831478a41852082902),(455,p 0xb5ac99083873182108),(454,p 0x2d6b1084073182108)] ?_
  decide +kernel

theorem step8433 : Forces 15 137 12 [1,3,11,0,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step17422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17423⟩, True.intro⟩, step17424⟩, True.intro⟩, step17425⟩, True.intro⟩, True.intro⟩, step17426⟩, step17427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8434 : Forces 15 137 12 [1,3,0,11,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8435 : Forces 15 137 12 [1,3,0,0,9,11,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8436 : Forces 15 137 12 [1,3,0,0,9,0,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x75d396a18b48b5a0992628f2c518828c2),(323,p 0x3ae9ab50b5a4990628d2c518828c2),(322,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step8437 : Forces 15 137 12 [1,3,0,0,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8438 : Forces 15 137 12 [1,3,0,0,9,0,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step3665 : Forces 15 137 11 [1,3,0,0,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8433⟩, step8434⟩, True.intro⟩, step8435⟩, True.intro⟩, step8436⟩, True.intro⟩, True.intro⟩, step8437⟩, step8438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3666 : Forces 15 137 11 [1,3,0,0,9,0,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 10003 [(62,p 0x1d398b1cc51d5cb41ca94628f3c718838c2),(247,p 0x1d398b1cc5195ca41c990628f34518828c2),(617,p 0x1d398b1cc5195ca41c990628f2c518828c2),(123,p 0xe98c59544841c78e62891c318818c2),(124,p 0x63184d121071e318a1c318818c2)] ?_
  decide +kernel

theorem step3667 : Forces 15 137 11 [1,3,0,0,9,0,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step1893 : Forces 15 137 10 [1,3,0,0,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3661⟩, step3662⟩, True.intro⟩, step3663⟩, True.intro⟩, step3664⟩, step3665⟩, True.intro⟩, step3666⟩, step3667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3668 : Forces 15 137 11 [1,3,0,0,0,9,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step3669 : Forces 15 137 11 [1,3,10,0,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step3670 : Forces 15 137 11 [1,3,0,10,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(64,p 0x1d74e5a8eae5a0e29062641483c718838c2),(191,p 0x1d74e5a8cae520e290622394834518828c2),(573,p 0x1d74e5a8caa520e29062239482c518828c2),(64,p 0x1d74e5a8baa520e25061e39482c518828c2),(63,p 0x1d64b5a8aa6420e21061a294824418820c2),(255,p 0x3ab96b51544841c294a24318818c2)] ?_
  decide +kernel

theorem step3671 : Forces 15 137 11 [1,3,0,0,10,9,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3672 : Forces 15 137 11 [1,3,0,0,0,9,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step8439 : Forces 15 137 12 [1,3,0,0,0,9,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step8440 : Forces 15 137 12 [1,3,11,0,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step8441 : Forces 15 137 12 [1,3,0,11,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 9998 [(123,p 0xeba72d439692e5a0e29062641483c718838c2),(247,p 0xeba72d431692a520e29062239482c518828c2),(494,p 0xeba72d431692a520e29061e39482c518828c2),(185,p 0xeb25ad42d692a4a0e21061e294824418820c2),(124,p 0x3a5ad644841c294a1c318818c2)] ?_
  decide +kernel

theorem step8442 : Forces 15 137 12 [1,3,0,0,11,9,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8443 : Forces 15 137 12 [1,3,0,0,0,9,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step8444 : Forces 15 137 12 [1,3,0,0,0,9,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0xe9cc58e62873125cb41c520c44f34518828c2),(312,p 0xe9cc58e62863125ca41c4a0c44f34518828c2),(313,p 0xe9cc58e62863125ca41c4a0c44f2c518828c2)] ?_
  decide +kernel

theorem step8445 : Forces 15 137 12 [1,3,0,0,0,9,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step3673 : Forces 15 137 11 [1,3,0,0,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8440⟩, step8441⟩, step8442⟩, True.intro⟩, True.intro⟩, step8443⟩, True.intro⟩, True.intro⟩, step8444⟩, step8445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3674 : Forces 15 137 11 [1,3,0,0,0,9,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x1d398b1cc5195ca41c520c44f34518828c2),(133,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(133,p 0x1d398b1cc51754941c420c3cd24418820c2),(134,p 0x74c62caa2420e3491c318818c2),(266,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step3675 : Forces 15 137 11 [1,3,0,0,0,9,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(476,p 0xe9cb51954a41c520c44f2c518828c2),(476,p 0xe9cb51954a41c4a0c44f2c518828c2),(477,p 0xb5acaa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step1894 : Forces 15 137 10 [1,3,0,0,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3669⟩, step3670⟩, step3671⟩, True.intro⟩, True.intro⟩, step3672⟩, step3673⟩, True.intro⟩, step3674⟩, step3675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1895 : Forces 15 137 10 [1,3,0,0,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x3ae9cb5172d2814939344f2c518828c2),(357,p 0x3ae98b517292814939344d2c418820c2),(358,p 0x74b5ac992940f2c91c318818c2)] ?_
  decide +kernel

end Pure15L137
