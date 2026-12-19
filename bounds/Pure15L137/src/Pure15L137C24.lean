import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3676 : Forces 15 137 11 [1,3,0,0,0,0,5,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step8446 : Forces 15 137 12 [1,3,10,0,0,0,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step8447 : Forces 15 137 12 [1,3,10,11,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 9998 [(263,p 0xeba72d439692e5a0e5511ca40e51862883142),(526,p 0xeba62d42d692a520e4cf18a40a51852882942),(527,p 0x1d64b5a85ad24c941c79a2948),(526,p 0x365ad621081e294a)] ?_
  decide +kernel

theorem step17428 : Forces 15 137 13 [1,3,10,0,11,0,5,0,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17429 : Forces 15 137 13 [1,3,10,12,11,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17430 : Forces 15 137 13 [1,3,10,0,11,12,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17431 : Forces 15 137 13 [1,3,10,0,11,0,5,12,9,7,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17432 : Forces 15 137 13 [1,3,10,0,11,0,5,0,9,7,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17433 : Forces 15 137 13 [1,3,10,0,11,0,5,0,9,7,0,12,6,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e4c831478a41852082902),(455,p 0xb5ac99083873182108),(454,p 0x2d6b1084073182108)] ?_
  decide +kernel

theorem step8448 : Forces 15 137 12 [1,3,10,0,11,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step17428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17429⟩, True.intro⟩, step17430⟩, True.intro⟩, step17431⟩, True.intro⟩, True.intro⟩, step17432⟩, step17433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8449 : Forces 15 137 12 [1,3,10,0,0,11,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step8450 : Forces 15 137 12 [1,3,10,0,0,0,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8451 : Forces 15 137 12 [1,3,10,0,0,0,5,0,9,7,11,0,6,2] [] Required := by
  refine priced 9996 [(312,p 0xe9cc58e62873125cb41caa678e41862083102),(157,p 0xe9cc58e62873125cb41caa278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278a41852082902),(156,p 0x3a63164c941c79a48841842082102),(157,p 0x318c)] ?_
  decide +kernel

theorem step8452 : Forces 15 137 12 [1,3,10,0,0,0,5,0,9,7,0,11,6,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a862d254a41c99e78a41852082902),(1,p 0x5ad64c841c79a2108)] ?_
  decide +kernel

theorem step3677 : Forces 15 137 11 [1,3,10,0,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8447⟩, step8448⟩, step8449⟩, True.intro⟩, step8450⟩, True.intro⟩, True.intro⟩, step8451⟩, step8452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3678 : Forces 15 137 11 [1,3,0,10,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 51 [(1,p 0x1d74e5a862d25ca41caa239482c518828c2),(2,p 0x1d74e5a862d254a41caa239482c518828c2),(1,p 0x1d74e5a862d254a41ca9e39482c518828c2),(1,p 0x1d74d5a85ad254a41c99e39482c518828c2),(1,p 0xeae5ad44c841c79a294824418820c2)] ?_
  decide +kernel

theorem step8453 : Forces 15 137 12 [1,3,0,0,10,0,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17434 : Forces 15 137 13 [1,3,11,0,10,0,5,0,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17435 : Forces 15 137 13 [1,3,11,12,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17436 : Forces 15 137 13 [1,3,11,0,10,12,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17437 : Forces 15 137 13 [1,3,11,0,10,0,5,12,9,7,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17438 : Forces 15 137 13 [1,3,11,0,10,0,5,0,9,7,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17439 : Forces 15 137 13 [1,3,11,0,10,0,5,0,9,7,0,12,6,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e4c831478a41852082902),(455,p 0xb5ac99083873182108),(454,p 0x2d6b1084073182108)] ?_
  decide +kernel

theorem step8454 : Forces 15 137 12 [1,3,11,0,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step17434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17435⟩, True.intro⟩, step17436⟩, True.intro⟩, step17437⟩, True.intro⟩, True.intro⟩, step17438⟩, step17439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8455 : Forces 15 137 12 [1,3,0,11,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8456 : Forces 15 137 12 [1,3,0,0,10,11,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step8457 : Forces 15 137 12 [1,3,0,0,10,0,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8458 : Forces 15 137 12 [1,3,0,0,10,0,5,0,9,7,11,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8459 : Forces 15 137 12 [1,3,0,0,10,0,5,0,9,7,0,11,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3679 : Forces 15 137 11 [1,3,0,0,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8454⟩, step8455⟩, True.intro⟩, step8456⟩, True.intro⟩, step8457⟩, True.intro⟩, True.intro⟩, step8458⟩, step8459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8460 : Forces 15 137 12 [1,3,0,0,0,10,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step8461 : Forces 15 137 12 [1,3,11,0,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step8462 : Forces 15 137 12 [1,3,0,11,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 9998 [(123,p 0xeba72d439692e5a0e29062641483c718838c2),(247,p 0xeba72d431692a520e29062239482c518828c2),(494,p 0xeba72d431692a520e29061e39482c518828c2),(185,p 0xeb25ad42d692a4a0e21061e294824418820c2),(124,p 0x3a5ad644841c294a1c318818c2)] ?_
  decide +kernel

theorem step8463 : Forces 15 137 12 [1,3,0,0,11,10,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8464 : Forces 15 137 12 [1,3,0,0,0,10,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8465 : Forces 15 137 12 [1,3,0,0,0,10,5,0,9,7,11,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0xe9cc58e62873125cb41c520c44f34518828c2),(312,p 0xe9cc58e62863125ca41c4a0c44f34518828c2),(313,p 0xe9cc58e62863125ca41c4a0c44f2c518828c2)] ?_
  decide +kernel

theorem step8466 : Forces 15 137 12 [1,3,0,0,0,10,5,0,9,7,0,11,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c520c44f2c518828c2),(477,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step3680 : Forces 15 137 11 [1,3,0,0,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8461⟩, step8462⟩, step8463⟩, True.intro⟩, True.intro⟩, step8464⟩, True.intro⟩, True.intro⟩, step8465⟩, step8466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3681 : Forces 15 137 11 [1,3,0,0,0,0,5,10,9,7,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0xeba72d42d6916b41544f2c518828c2),(334,p 0x75d396a16b49544f2c518828c2),(333,p 0x75d396a16b49344d2c518828c2),(333,p 0x3ab96b50f2c91c318818c2)] ?_
  decide +kernel

theorem step3682 : Forces 15 137 11 [1,3,0,0,0,0,5,0,9,7,10,0,6,2] [] Required := by
  refine priced 9995 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(312,p 0x1d398b1cc50c624b94839344f2c518828c2),(625,p 0x631818c6)] ?_
  decide +kernel

theorem step3683 : Forces 15 137 11 [1,3,0,0,0,0,5,0,9,7,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step1896 : Forces 15 137 10 [1,3,0,0,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3677⟩, step3678⟩, step3679⟩, step3680⟩, True.intro⟩, step3681⟩, True.intro⟩, True.intro⟩, step3682⟩, step3683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1897 : Forces 15 137 10 [1,3,0,0,0,0,5,0,0,7,9,0,6,2] [] Required := by
  refine priced 10002 [(27,p 0x3a7316398a32b96839544f34518828c2),(782,p 0x3a7316398a32b94839344f34518828c2),(27,p 0x3a7316398a32b94839344d2c518828c2),(119,p 0x3a7316398a2eb9483913cb24418820c2),(66,p 0x398c2e990838f3491c318818c2),(53,p 0x398c2a990838f3491c318818c2),(67,p 0x358c2a890838f2c91c318818c2),(13,p 0x318c26890838f2c91c318818c2),(66,p 0xc630990840f2c91c318818c2),(53,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step1898 : Forces 15 137 10 [1,3,0,0,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine priced 10001 [(130,p 0x1d396a32a94839544f2c518828c2),(653,p 0x1d396a32a94839344f2c518828c2),(43,p 0x1d396a32a94839344f2c418820c2),(131,p 0x1d396a2ea9483933cf2c418820c2),(43,p 0x1d396a2ea9483913cd2c418820c2),(130,p 0x2d6b2a990838f3491c318818c2),(44,p 0x2d6b2a890838f3491c318818c2),(304,p 0x2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1899 : Forces 15 137 10 [1,3,0,0,0,0,5,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2b94839344f34518828c2),(2,p 0x74e62cbaea9283913cd24418820c2),(2,p 0xe630aaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step1900 : Forces 15 137 10 [1,3,9,0,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595ca41c9a278c41852082902),(1,p 0x3a73165d74c941c89e58841842082102),(1,p 0x55321081a294a)] ?_
  decide +kernel

theorem step1901 : Forces 15 137 10 [1,3,0,9,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x3a731675754a41c99e39482c518828c2),(312,p 0x3a73166d754a41c99e39482c518828c2),(313,p 0x3a73166d754a41c99e39482c418820c2),(312,p 0x3a731665754a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step3684 : Forces 15 137 11 [1,3,0,0,9,0,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3685 : Forces 15 137 11 [1,3,10,0,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(110,p 0x1d398b3aeae5a0e54931478e41872083902),(330,p 0x1d398b3acae520e4c831478a41852082902),(219,p 0x1d398b3abae520e4c831478a41852082902),(550,p 0x1d398b2eba64a0e44731458841842082102),(110,p 0x18c6154c8420398c),(219,p 0x154c8420318c)] ?_
  decide +kernel

theorem step3686 : Forces 15 137 11 [1,3,0,10,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b2ebaa4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step3687 : Forces 15 137 11 [1,3,0,0,9,10,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3aeae5a0e29061282913c718838c2),(1,p 0x1d398b32ba64a0e210610828b24318818c2),(1,p 0xe9cc5975d3250710830b24318818c2),(1,p 0x74c62cba689083891c318818c2)] ?_
  decide +kernel

theorem step3688 : Forces 15 137 11 [1,3,0,0,9,0,5,10,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(800,p 0x1d398b3ab96940a49c992628f2c518828c2),(133,p 0x1d398b3ab94940a49c890628d2c518828c2),(267,p 0x1d398b2ea92940949c78e628b24318818c2)] ?_
  decide +kernel

theorem step3689 : Forces 15 137 11 [1,3,0,0,9,0,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 10005 [(167,p 0x1d398b3a72925cb41ca92628f3c618830c2),(166,p 0x1d398b3a62925ca41c992628f34518828c2),(167,p 0x1d398b3a62925ca41c992628f2c518828c2),(167,p 0x1d398b3a62925ca41c990628f2c518828c2),(500,p 0x1d398b2e5a924c941c88e628b24418820c2)] ?_
  decide +kernel

theorem step3690 : Forces 15 137 11 [1,3,0,0,9,0,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 10003 [(62,p 0x1d398b1cc51d5cb41ca94628f3c718838c2),(247,p 0x1d398b1cc5195ca41c990628f34518828c2),(617,p 0x1d398b1cc5195ca41c990628f2c518828c2),(123,p 0xe98c59544841c78e62891c318818c2),(124,p 0x63184d121071e318a1c318818c2)] ?_
  decide +kernel

theorem step3691 : Forces 15 137 11 [1,3,0,0,9,0,5,0,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(286,p 0x7595ca41c992628f34518828c2),(143,p 0x7595ca41c992628f2c518828c2),(285,p 0x7595ca41c990628f2c518828c2),(286,p 0x5d54c941c78e628b2c418820c2),(429,p 0x5d54c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step1902 : Forces 15 137 10 [1,3,0,0,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step3684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3685⟩, step3686⟩, True.intro⟩, step3687⟩, True.intro⟩, step3688⟩, step3689⟩, step3690⟩, True.intro⟩, step3691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1903 : Forces 15 137 10 [1,3,0,0,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10007 [(320,p 0x3a731675d64b41c5a0c4d13c718838c2),(36,p 0x3a731675d5cb41c520c4d13c718838c2),(62,p 0x3a731675754941c4a0c44d24418820c2),(178,p 0x3a73166574c941c4a0c44d24418820c2),(480,p 0x3a73166574c941c420c3cb24418820c2),(8,p 0x3a63165d544841c420c3c91c318818c2),(107,p 0x358c2e9a2420e3491c318818c2)] ?_
  decide +kernel

theorem step1904 : Forces 15 137 10 [1,3,0,0,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x3a73167572d2814939344f2c518828c2),(357,p 0x3a7316657292814939344d2c418820c2),(358,p 0x398c2a992940f2c91c318818c2)] ?_
  decide +kernel

theorem step1905 : Forces 15 137 10 [1,3,0,0,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 10003 [(26,p 0x3a731674e524b9683954d13c718838c2),(209,p 0x3a731674e524b9683954cf3c618830c2),(131,p 0x3a731674c524b9683934cf2c518828c2),(208,p 0x3a731674c524b94839344f2c518828c2),(27,p 0x3a731664b524b94839344d2c518828c2),(600,p 0x3a73165cb52499283913cb24418820c2)] ?_
  decide +kernel

theorem step1906 : Forces 15 137 10 [1,3,0,0,0,0,5,0,0,9,7,0,6,2] [] Required := by
  refine priced 10002 [(215,p 0x3a7316398a32b96839344f34518828c2),(430,p 0x3a7316398a32b94839344f34518828c2),(215,p 0x3a7316398a32b94839344f2c518828c2),(108,p 0x3a7316398a3299283913cb24418820c2),(215,p 0x318c2a890838f2c91c318818c2),(107,p 0x63184d121071e294a1c318818c2)] ?_
  decide +kernel

theorem step1907 : Forces 15 137 10 [1,3,0,0,0,0,5,0,0,0,7,9,6,2] [] Required := by
  refine priced 10001 [(62,p 0xebaa94839344f2c518828c2),(185,p 0xeb2a94839344f2c518828c2),(494,p 0xeaea94839344f2c518828c2),(185,p 0xeaea94839344f2c418820c2),(93,p 0xbaa99283913cb24418820c2),(92,p 0xbaa99283913cb24318818c2),(370,p 0xaaa890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1247 : Forces 15 137 9 [1,3,0,0,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step1899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1900⟩, step1901⟩, step1902⟩, step1903⟩, True.intro⟩, step1904⟩, step1905⟩, step1906⟩, True.intro⟩, step1907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step728 : Forces 15 137 8 [1,3,0,0,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1247
  decide +kernel

theorem step729 : Forces 15 137 8 [1,3,0,0,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(811,p 0x3aeb2a94839344f2c518828c2),(180,p 0x3acaaa9283933cd24418820c2),(90,p 0x3abaa99283913cb24418820c2),(270,p 0x2eaaa990838f3491c318818c2),(90,p 0x2eaaa890838f2c91c318818c2),(271,p 0x4a52)] ?_
  decide +kernel

theorem step395 : Forces 15 137 7 [1,3,0,0,0,0,0,5,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0x3aebaeb25a5055344f34518828c2),(2,p 0x3aebabae52504d13cd24418820c2),(2,p 0x3aeaeaaa4a5044f3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

theorem step396 : Forces 15 137 7 [1,3,6,0,0,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(149,p 0x1d75d7592d282eaa678c41862083102),(123,p 0x1d75d7592d282a9a278c41862083102),(124,p 0x1d75d7592d282a9a278c41852082902),(248,p 0x1d75d65729282a99e68a41852082902),(148,p 0x1d75d65729282689e58a41842082102),(495,p 0x1d7595d525282279a48841842082102),(1238,p 0x1d6575494a479a294a)] ?_
  decide +kernel

theorem step397 : Forces 15 137 7 [1,3,0,6,0,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(54,p 0x1d75d75d31282aaa6414834618830c2),(107,p 0x1d75d7592d282a9a2414834518828c2),(377,p 0x1d75d7592d282a9a2394834518828c2),(107,p 0x1d75d7592d282a9a239482c518828c2),(323,p 0x1d75d5d729282689e314824418820c2),(269,p 0x1d7595d529282689a314824418820c2),(376,p 0x366318)] ?_
  decide +kernel

theorem step398 : Forces 15 137 7 [1,3,0,0,6,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0x1d75d75931282a992629134618830c2),(357,p 0x1d75d7592d282a992628f34518828c2),(357,p 0x1d75d7572d282a990628d2c518828c2),(357,p 0x1d75755325282268c62891c318818c2),(179,p 0x366318)] ?_
  decide +kernel

theorem step730 : Forces 15 137 8 [1,3,0,0,0,6,0,5,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x1d75d7592d282a49cc44f34518828c2),(2,p 0x1d75d5d729282641cc3cd24418820c2),(2,p 0x1d75755525282239cc3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

theorem step731 : Forces 15 137 8 [1,3,7,0,0,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(318,p 0xebaebac96941528e62278c41862083102),(159,p 0xebaebac96941324e62268c41862083102),(18,p 0xebaeb2b94941324e61e68841842082102),(415,p 0xebaeaeb94941320e61e68841842082102),(309,p 0xebacaea94941120e61a48841842082102),(44,p 0xebacaea92941120e61a2108),(36,p 0xebacae992941120e61a2108),(44,p 0xebabaa99294111ce61a2108),(927,p 0x3acaea92948739c294a)] ?_
  decide +kernel

theorem step732 : Forces 15 137 8 [1,3,0,7,0,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(54,p 0xebaebae98941528e626414834618830c2),(107,p 0xebaebac96941524e622414834518828c2),(377,p 0xebaebac96941524e622394834518828c2),(107,p 0xebaebac96941524e62239482c518828c2),(323,p 0xebaeaeb94941320e61e314824418820c2),(269,p 0xebacaea94941320e61a314824418820c2),(376,p 0x366318)] ?_
  decide +kernel

theorem step733 : Forces 15 137 8 [1,3,0,0,7,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xebaebac98941524e612729134618830c2),(357,p 0xebaebac96941524e612728f34518828c2),(357,p 0xebaebab96941524e610728d2c518828c2),(357,p 0x1d75755325281073891c318818c2),(179,p 0x366318)] ?_
  decide +kernel

theorem step734 : Forces 15 137 8 [1,3,0,0,0,6,7,5,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xebaebac96940a49c4a4c44f34518828c2),(416,p 0xebaeb2b94940a49c4a4c44d2c418820c2),(417,p 0x75d75954a4a0524e44b2c418820c2)] ?_
  decide +kernel

theorem step735 : Forces 15 137 8 [1,3,0,0,0,6,0,5,7,0,0,0,0,2] [] Required := by
  refine priced 10000 [(90,p 0xebaeba729235482e51cc4d134618830c2),(270,p 0xebaeba729231482a51cc4d134618830c2),(292,p 0xebaeb25a922d482a49cc44d2c518828c2),(34,p 0xebaeb25a922d482649cc44d2c518828c2),(45,p 0xebaeae5a9229482649cc3cd2c418820c2),(281,p 0xebaeae529229482641cc34b24418820c2),(57,p 0x75d65529492639cc34b1c318818c2),(191,p 0x1d75954a52441ce3491c318818c2)] ?_
  decide +kernel

theorem step736 : Forces 15 137 8 [1,3,0,0,0,6,0,5,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0xebae9cb5192d282a51cc44f34618830c2),(238,p 0xebae9cb5192d282a51cc44d2c518828c2),(238,p 0xebae98b51529282641cc3cd24418820c2),(238,p 0xebac96b51529282241cc3491c318818c2),(239,p 0x366318)] ?_
  decide +kernel

theorem step737 : Forces 15 137 8 [1,3,0,0,0,6,0,5,0,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xeba73167572d282649cc44d2c518828c2),(1,p 0xeba73166572d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step738 : Forces 15 137 8 [1,3,0,0,0,6,0,5,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(228,p 0xe9cd61d75d31282a51cc4d134618830c2),(171,p 0xe9cd61d75931282a51cc4cf34618830c2),(712,p 0xe9cd61d65529282641cc3cd24418820c2),(29,p 0xe9cd6195d525282239cc3491c318818c2),(114,p 0xe9cd61955525282239cc3491c318818c2),(28,p 0xe9cd61755525282239cc3491c318818c2),(29,p 0xe9cd61755325282239cc3491c318818c2),(114,p 0x3a73585d54c94a039ce3491c318818c2),(284,p 0xd6b45294)] ?_
  decide +kernel

theorem step1248 : Forces 15 137 9 [1,3,0,0,0,6,0,5,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step1249 : Forces 15 137 9 [1,3,8,0,0,6,0,5,0,0,0,0,7,2] [] Required := by
  refine priced 10002 [(826,p 0x3aebab96941524e62268c41852082902),(91,p 0x3aeaea94941320e61e58841842082102),(92,p 0x3acaea94941120e61a48841842082102),(92,p 0xeb2baa4a504483986922106),(275,p 0x3abaa99294111ce61a2108),(459,p 0xcaeaa64a501ce7162108)] ?_
  decide +kernel

theorem step1250 : Forces 15 137 9 [1,3,0,8,0,6,0,5,0,0,0,0,7,2] [] Required := by
  refine priced 10003 [(247,p 0x3aebae98941528e626414834618830c2),(154,p 0x3aebab96941528e622414834618830c2),(93,p 0x3aebab94941528e622394834418820c2),(139,p 0x3aeb2b94941324e61e314824418820c2),(123,p 0x3aeb2b94941320e61e314824418820c2),(77,p 0x3aeaeb94941320e61e314824418820c2),(139,p 0x3aeaea94941320e61a314824418820c2),(124,p 0x3aeaea94941120e61a314824418820c2),(139,p 0x3adaea94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step1251 : Forces 15 137 9 [1,3,0,0,8,6,0,5,0,0,0,0,7,2] [] Required := by
  refine priced 10002 [(161,p 0x3aebae98941528e612729134618830c2),(215,p 0x3aebac98941528e612728f34618830c2),(108,p 0x3aebac96941528e612728f34618830c2),(215,p 0x3aebac96941524e612728f34618830c2),(54,p 0x3aeb2a94941320e610728d24418820c2),(430,p 0x1d6574c94a088e73091c318818c2),(215,p 0x6318)] ?_
  decide +kernel

theorem step1252 : Forces 15 137 9 [1,3,0,0,0,6,8,5,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(415,p 0x3aebab96940a49c524c45134518828c2),(290,p 0x3aeb2b94940a49c4a4c44f24418820c2),(166,p 0x3aeb2b94940949c4a4c44b24418820c2),(291,p 0x3aeb2a94940949c4a4c44b24418820c2),(83,p 0xeb2ba64a5034b24418820c2),(83,p 0xeb2ba64a503491c318818c2),(83,p 0xeaeba64a503491c318818c2),(124,p 0x32bae4a522c91c318818c2)] ?_
  decide +kernel

theorem step1253 : Forces 15 137 9 [1,3,0,0,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine priced 10001 [(476,p 0x3aeba6a9231482a51cc4cf34618830c2),(143,p 0x3aeb25a922d482649cc44d2c418820c2),(143,p 0x3aeae5a9229482649cc3cd24418820c2),(143,p 0x3aeae5a9229482649cc34d24418820c2),(143,p 0x3aeae529229482649cc34d24418820c2),(95,p 0x1d5d529492239cc3491c318818c2),(143,p 0x1d5ca52839ce3491c318818c2)] ?_
  decide +kernel

theorem step3692 : Forces 15 137 11 [1,3,0,0,0,6,0,5,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3693 : Forces 15 137 11 [1,3,10,0,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 10001 [(182,p 0x1d74e5a8c96941528e62278c41862083102),(182,p 0x1d74e5a8c96941528e62268c41862083102),(181,p 0x1d74e5a8c96941524e62268c41862083102),(182,p 0x1d74e5a8b96941524e62268c41852082902),(364,p 0x7592d6a2a52504483986922106),(364,p 0x7592d6a2a4a504483986922106)] ?_
  decide +kernel

theorem step3694 : Forces 15 137 11 [1,3,0,10,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 10001 [(185,p 0x1d74e5a8c96941528e622394834618830c2),(556,p 0x1d74e5a8c96941528e622394834518828c2),(185,p 0x1d74c5a8b94941320e61e314824418820c2),(185,p 0x1d64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step3695 : Forces 15 137 11 [1,3,0,0,10,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 9999 [(91,p 0x1d74e5a8e98941528e612729134618830c2),(500,p 0x1d74e5a8c96941528e612728f34618830c2),(45,p 0x1d74e5a8c96941524e610728f34618830c2),(182,p 0x1d74e5a8b94941320e610728d2c418820c2),(364,p 0xeb25ad45494a088e73091c318818c2)] ?_
  decide +kernel

theorem step3696 : Forces 15 137 11 [1,3,0,0,0,6,10,5,0,8,0,0,7,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step3697 : Forces 15 137 11 [1,3,0,0,0,6,0,5,10,8,0,0,7,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step3698 : Forces 15 137 11 [1,3,0,0,0,6,0,5,0,8,10,0,7,2] [] Required := by
  refine priced 10005 [(455,p 0x1d398b1cc5192d282a51cc44f34618830c2),(151,p 0x1d398b1cc5172d282a49cc44d2c418820c2),(303,p 0x1d398b1cc5172d282649cc44d2c418820c2),(152,p 0x1d398b1cc5172d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step8467 : Forces 15 137 12 [1,3,0,0,0,6,0,5,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step17440 : Forces 15 137 13 [1,3,11,0,0,6,0,5,0,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step17441 : Forces 15 137 13 [1,3,11,12,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step17442 : Forces 15 137 13 [1,3,11,0,12,6,0,5,0,8,0,10,7,2] [] Required := by
  refine priced 10001 [(286,p 0x3a72d464b4a0a94730839478c41862083102),(571,p 0x3a72d45cb4a0a92730839468c41852082902),(572,p 0x172d6a2a4a504473982108)] ?_
  decide +kernel

theorem step17443 : Forces 15 137 13 [1,3,11,0,0,6,12,5,0,8,0,10,7,2] [] Required := by
  refine collision 6 8 11 13 17 ?_
  decide +kernel

theorem step17444 : Forces 15 137 13 [1,3,11,0,0,6,0,5,12,8,0,10,7,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step17445 : Forces 15 137 13 [1,3,11,0,0,6,0,5,0,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step8468 : Forces 15 137 12 [1,3,11,0,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step17440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17441⟩, step17442⟩, True.intro⟩, step17443⟩, True.intro⟩, step17444⟩, True.intro⟩, step17445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8469 : Forces 15 137 12 [1,3,0,11,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(556,p 0x74c5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x64b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step8470 : Forces 15 137 12 [1,3,0,0,11,6,0,5,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step8471 : Forces 15 137 12 [1,3,0,0,0,6,11,5,0,8,0,10,7,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step8472 : Forces 15 137 12 [1,3,0,0,0,6,0,5,11,8,0,10,7,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step8473 : Forces 15 137 12 [1,3,0,0,0,6,0,5,0,8,11,10,7,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step3699 : Forces 15 137 11 [1,3,0,0,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step8467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8468⟩, step8469⟩, step8470⟩, True.intro⟩, step8471⟩, True.intro⟩, step8472⟩, True.intro⟩, step8473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1908 : Forces 15 137 10 [1,3,0,0,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step3692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3693⟩, step3694⟩, step3695⟩, True.intro⟩, step3696⟩, True.intro⟩, step3697⟩, True.intro⟩, step3698⟩, step3699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1254 : Forces 15 137 9 [1,3,0,0,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine advance 12 14 ?_ step1908
  decide +kernel

theorem step1255 : Forces 15 137 9 [1,3,0,0,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine priced 10003 [(313,p 0x3a73167572d282649cc44d34618830c2),(625,p 0x3a73166d72d282649cc44d2c418820c2),(312,p 0x3a73166572d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step3700 : Forces 15 137 11 [1,3,0,0,0,6,0,5,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3701 : Forces 15 137 11 [1,3,10,0,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine priced 10003 [(385,p 0xebac96941324e62268c41862083102),(384,p 0xeb2a94941120e61e68841842082102),(385,p 0xeb2a94941120e61a58841842082102),(1154,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3702 : Forces 15 137 11 [1,3,0,10,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine priced 9996 [(185,p 0xebae98941528e626414834618830c2),(185,p 0xebac96941528e626414834618830c2),(741,p 0xeb2a94941320e61e314824418820c2),(185,p 0xeaea94941120e61a314824418820c2),(556,p 0x2a4a52)] ?_
  decide +kernel

theorem step3703 : Forces 15 137 11 [1,3,0,0,10,6,0,5,0,0,0,8,7,2] [] Required := by
  refine priced 9999 [(233,p 0xebae98941528e612729134618830c2),(232,p 0xebad98941528e612729134618830c2),(155,p 0xebac96941524e610728f34618830c2),(155,p 0xeb2a94941120e60e728d24418820c2),(543,p 0x6554c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step3704 : Forces 15 137 11 [1,3,0,0,0,6,10,5,0,0,0,8,7,2] [] Required := by
  refine collision 6 8 11 13 15 ?_
  decide +kernel

theorem step3705 : Forces 15 137 11 [1,3,0,0,0,6,0,5,10,0,0,8,7,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step8474 : Forces 15 137 12 [1,3,0,0,0,6,0,5,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8475 : Forces 15 137 12 [1,3,11,0,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8476 : Forces 15 137 12 [1,3,0,11,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(556,p 0x74c5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x64b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step8477 : Forces 15 137 12 [1,3,0,0,11,6,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step8478 : Forces 15 137 12 [1,3,0,0,0,6,11,5,0,10,0,8,7,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step8479 : Forces 15 137 12 [1,3,0,0,0,6,0,5,11,10,0,8,7,2] [] Required := by
  refine priced 10005 [(519,p 0x74e5a872d231682a51cc4d134618830c2),(148,p 0x3a62d42d692641cc34d24418820c2),(74,p 0x3a62d42d692641cc34b24418820c2),(148,p 0x1b2d6a2641cc34b24418820c2),(74,p 0x192d6a2241cc34b24418820c2),(370,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8480 : Forces 15 137 12 [1,3,0,0,0,6,0,5,0,10,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3706 : Forces 15 137 11 [1,3,0,0,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step8474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8475⟩, step8476⟩, step8477⟩, True.intro⟩, step8478⟩, True.intro⟩, step8479⟩, True.intro⟩, step8480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3707 : Forces 15 137 11 [1,3,0,0,0,6,0,5,0,0,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1909 : Forces 15 137 10 [1,3,0,0,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step3700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3701⟩, step3702⟩, step3703⟩, True.intro⟩, step3704⟩, True.intro⟩, step3705⟩, step3706⟩, step3707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1256 : Forces 15 137 9 [1,3,0,0,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine advance 12 14 ?_ step1909
  decide +kernel

theorem step739 : Forces 15 137 8 [1,3,0,0,0,6,0,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step1248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1249⟩, step1250⟩, step1251⟩, True.intro⟩, step1252⟩, True.intro⟩, step1253⟩, step1254⟩, step1255⟩, step1256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399 : Forces 15 137 7 [1,3,0,0,0,6,0,5,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step731⟩, step732⟩, step733⟩, True.intro⟩, step734⟩, True.intro⟩, step735⟩, step736⟩, step737⟩, step738⟩, step739⟩, True.intro⟩
  decide +kernel

theorem step400 : Forces 15 137 7 [1,3,0,0,0,0,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1d75d7592d2814939344f34518828c2),(416,p 0x1d75d657292814939344d2c418820c2),(417,p 0x1d75d655292814939144b2c418820c2)] ?_
  decide +kernel

theorem step401 : Forces 15 137 7 [1,3,0,0,0,0,0,5,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(90,p 0x1d75d74e5246a905d54d134618830c2),(270,p 0x1d75d74e52462905554d134618830c2),(292,p 0x1d75d64b5245a9055344d2c518828c2),(34,p 0x1d75d64b5245a904d344d2c518828c2),(45,p 0x1d75d5cb52452904d33cd2c418820c2),(281,p 0x1d75d5ca52452904d134b24418820c2),(57,p 0xebacaa52924cf34b1c318818c2),(191,p 0xebacaa529244d3491c318818c2)] ?_
  decide +kernel

end Pure15L137
