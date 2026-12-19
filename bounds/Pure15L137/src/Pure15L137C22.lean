import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3636 : Forces 15 137 11 [1,3,0,0,0,0,5,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step8369 : Forces 15 137 12 [1,3,10,0,0,0,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step8370 : Forces 15 137 12 [1,3,10,11,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad44c841c79a2948)] ?_
  decide +kernel

theorem step17378 : Forces 15 137 13 [1,3,10,0,11,0,5,0,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17379 : Forces 15 137 13 [1,3,10,12,11,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17380 : Forces 15 137 13 [1,3,10,0,11,12,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17381 : Forces 15 137 13 [1,3,10,0,11,0,5,12,7,9,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17382 : Forces 15 137 13 [1,3,10,0,11,0,5,0,7,9,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17383 : Forces 15 137 13 [1,3,10,0,11,0,5,0,7,9,0,12,6,2] [] Required := by
  refine priced 10001 [(220,p 0x3a72d439692e520e4c831478a41852082902),(659,p 0x3a62d42d692a520e44731458a41852082902),(330,p 0xb5ac99083873182108),(1868,p 0x2d6b1084073182108),(330,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step8371 : Forces 15 137 12 [1,3,10,0,11,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step17378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17379⟩, True.intro⟩, step17380⟩, True.intro⟩, step17381⟩, True.intro⟩, True.intro⟩, step17382⟩, step17383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8372 : Forces 15 137 12 [1,3,10,0,0,11,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step8373 : Forces 15 137 12 [1,3,10,0,0,0,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8374 : Forces 15 137 12 [1,3,10,0,0,0,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 9996 [(312,p 0xe9cc58e62873125cb41caa678e41862083102),(157,p 0xe9cc58e62873125cb41caa278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278a41852082902),(156,p 0x3a63164c941c79a48841842082102),(157,p 0x318c)] ?_
  decide +kernel

theorem step8375 : Forces 15 137 12 [1,3,10,0,0,0,5,0,7,9,0,11,6,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a862d254a41c99e78a41852082902),(1,p 0x5ad64c841c79a2108)] ?_
  decide +kernel

theorem step3637 : Forces 15 137 11 [1,3,10,0,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8370⟩, step8371⟩, step8372⟩, True.intro⟩, step8373⟩, True.intro⟩, True.intro⟩, step8374⟩, step8375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8376 : Forces 15 137 12 [1,3,0,10,0,0,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8377 : Forces 15 137 12 [1,3,11,10,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 9998 [(263,p 0xeba72d439692e5a0e5511ca40e51862883142),(526,p 0xeba62d42d692a520e4cf18a40a51852882942),(527,p 0x1d64b5a85ad24c941c79a2948),(526,p 0x365ad621081e294a)] ?_
  decide +kernel

theorem step8378 : Forces 15 137 12 [1,3,0,10,11,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8379 : Forces 15 137 12 [1,3,0,10,0,11,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step8380 : Forces 15 137 12 [1,3,0,10,0,0,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8381 : Forces 15 137 12 [1,3,0,10,0,0,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 49 [(1,p 0xe9cc58e628731264b41cba641483c718838c2),(2,p 0xe9cc58e62873125cb41caa2394834518828c2),(1,p 0xe9cc58e62873125ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step17384 : Forces 15 137 13 [1,3,0,10,0,0,5,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17385 : Forces 15 137 13 [1,3,12,10,0,0,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step17386 : Forces 15 137 13 [1,3,0,10,12,0,5,0,7,9,0,11,6,2] [] Required := by
  refine priced 10003 [(25,p 0x3a72d439692e5a0e54931441883c718838c2),(98,p 0x3a72d439692e5a0e549314418834518828c2),(24,p 0x3a72d439692e520e549314418834518828c2),(443,p 0x3a72d431692e520e4c8314398834518828c2),(442,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17387 : Forces 15 137 13 [1,3,0,10,0,12,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step17388 : Forces 15 137 13 [1,3,0,10,0,0,5,12,7,9,0,11,6,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step17389 : Forces 15 137 13 [1,3,0,10,0,0,5,0,7,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8382 : Forces 15 137 12 [1,3,0,10,0,0,5,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step17384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17385⟩, True.intro⟩, step17386⟩, step17387⟩, True.intro⟩, step17388⟩, True.intro⟩, True.intro⟩, step17389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3638 : Forces 15 137 11 [1,3,0,10,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8377⟩, True.intro⟩, step8378⟩, step8379⟩, True.intro⟩, step8380⟩, True.intro⟩, True.intro⟩, step8381⟩, step8382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8383 : Forces 15 137 12 [1,3,0,0,10,0,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17390 : Forces 15 137 13 [1,3,11,0,10,0,5,0,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17391 : Forces 15 137 13 [1,3,11,12,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17392 : Forces 15 137 13 [1,3,11,0,10,12,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17393 : Forces 15 137 13 [1,3,11,0,10,0,5,12,7,9,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17394 : Forces 15 137 13 [1,3,11,0,10,0,5,0,7,9,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17395 : Forces 15 137 13 [1,3,11,0,10,0,5,0,7,9,0,12,6,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e4c831478a41852082902),(455,p 0xb5ac99083873182108),(454,p 0x2d6b1084073182108)] ?_
  decide +kernel

theorem step8384 : Forces 15 137 12 [1,3,11,0,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step17390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17391⟩, True.intro⟩, step17392⟩, True.intro⟩, step17393⟩, True.intro⟩, True.intro⟩, step17394⟩, step17395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8385 : Forces 15 137 12 [1,3,0,11,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8386 : Forces 15 137 12 [1,3,0,0,10,11,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step8387 : Forces 15 137 12 [1,3,0,0,10,0,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8388 : Forces 15 137 12 [1,3,0,0,10,0,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8389 : Forces 15 137 12 [1,3,0,0,10,0,5,0,7,9,0,11,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3639 : Forces 15 137 11 [1,3,0,0,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8384⟩, step8385⟩, True.intro⟩, step8386⟩, True.intro⟩, step8387⟩, True.intro⟩, True.intro⟩, step8388⟩, step8389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8390 : Forces 15 137 12 [1,3,0,0,0,10,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step8391 : Forces 15 137 12 [1,3,11,0,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step17396 : Forces 15 137 13 [1,3,0,11,0,10,5,0,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17397 : Forces 15 137 13 [1,3,12,11,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step17398 : Forces 15 137 13 [1,3,0,11,12,10,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17399 : Forces 15 137 13 [1,3,0,11,0,10,5,12,7,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step17400 : Forces 15 137 13 [1,3,0,11,0,10,5,0,7,9,12,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x74e62c731439892e5a0e29062239483c618830c2),(80,p 0x74e62c731439892e5a0e290622394824418820c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28684 : Forces 15 137 14 [1,3,0,11,0,10,5,0,7,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28685 : Forces 15 137 14 [1,3,13,11,0,10,5,0,7,9,0,12,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step28686 : Forces 15 137 14 [1,3,0,11,13,10,5,0,7,9,0,12,6,2] [] Required := by
  refine priced 50 [(2,p 0x1d396a1cb497290714830941442083c618830c2),(1,p 0xe9cb50e5a4a9483894184a0a34518828c2),(2,p 0x74b5a85ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step28687 : Forces 15 137 14 [1,3,0,11,0,10,5,13,7,9,0,12,6,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step28688 : Forces 15 137 14 [1,3,0,11,0,10,5,0,7,9,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17401 : Forces 15 137 13 [1,3,0,11,0,10,5,0,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step28684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28685⟩, True.intro⟩, step28686⟩, True.intro⟩, True.intro⟩, step28687⟩, True.intro⟩, True.intro⟩, step28688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8392 : Forces 15 137 12 [1,3,0,11,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step17396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17397⟩, True.intro⟩, step17398⟩, True.intro⟩, True.intro⟩, step17399⟩, True.intro⟩, True.intro⟩, step17400⟩, step17401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8393 : Forces 15 137 12 [1,3,0,0,11,10,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8394 : Forces 15 137 12 [1,3,0,0,0,10,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step8395 : Forces 15 137 12 [1,3,0,0,0,10,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0xe9cc58e62873125cb41c520c44f34518828c2),(312,p 0xe9cc58e62863125ca41c4a0c44f34518828c2),(313,p 0xe9cc58e62863125ca41c4a0c44f2c518828c2)] ?_
  decide +kernel

theorem step8396 : Forces 15 137 12 [1,3,0,0,0,10,5,0,7,9,0,11,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c520c44f2c518828c2),(477,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step3640 : Forces 15 137 11 [1,3,0,0,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8391⟩, step8392⟩, step8393⟩, True.intro⟩, True.intro⟩, step8394⟩, True.intro⟩, True.intro⟩, step8395⟩, step8396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3641 : Forces 15 137 11 [1,3,0,0,0,0,5,10,7,9,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0xeba72d42d6916b41544f2c518828c2),(334,p 0x75d396a16b49544f2c518828c2),(333,p 0x75d396a16b49344d2c518828c2),(333,p 0x3ab96b50f2c91c318818c2)] ?_
  decide +kernel

theorem step3642 : Forces 15 137 11 [1,3,0,0,0,0,5,0,7,9,10,0,6,2] [] Required := by
  refine priced 9995 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(312,p 0x1d398b1cc50c624b94839344f2c518828c2),(625,p 0x631818c6)] ?_
  decide +kernel

theorem step3643 : Forces 15 137 11 [1,3,0,0,0,0,5,0,7,9,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step1887 : Forces 15 137 10 [1,3,0,0,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3637⟩, step3638⟩, step3639⟩, step3640⟩, True.intro⟩, step3641⟩, True.intro⟩, True.intro⟩, step3642⟩, step3643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1888 : Forces 15 137 10 [1,3,0,0,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 10003 [(26,p 0x3a731674e524b9683954d13c718838c2),(209,p 0x3a731674e524b9683954cf3c618830c2),(131,p 0x3a731674c524b9683934cf2c518828c2),(208,p 0x3a731674c524b94839344f2c518828c2),(27,p 0x3a731664b524b94839344d2c518828c2),(600,p 0x3a73165cb52499283913cb24418820c2)] ?_
  decide +kernel

theorem step3644 : Forces 15 137 11 [1,3,0,0,0,0,5,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step3645 : Forces 15 137 11 [1,3,10,0,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step8397 : Forces 15 137 12 [1,3,0,10,0,0,5,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8398 : Forces 15 137 12 [1,3,11,10,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8399 : Forces 15 137 12 [1,3,0,10,11,0,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17402 : Forces 15 137 13 [1,3,0,10,0,11,5,0,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17403 : Forces 15 137 13 [1,3,12,10,0,11,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17404 : Forces 15 137 13 [1,3,0,10,12,11,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 9999 [(290,p 0x3ae9ca4972d0714830941442083c718838c2),(290,p 0x1d74c524a948389418420a2c518828c2),(145,p 0x1d64b524a948389418420a2c418820c2),(289,p 0xeb25a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step17405 : Forces 15 137 13 [1,3,0,10,0,11,5,12,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step28689 : Forces 15 137 14 [1,3,0,10,0,11,5,0,7,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28690 : Forces 15 137 14 [1,3,13,10,0,11,5,0,7,12,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28691 : Forces 15 137 14 [1,3,0,10,13,11,5,0,7,12,0,9,6,2] [] Required := by
  refine priced 9999 [(208,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(209,p 0x1d396a1cb497290714830941442083c718838c2),(416,p 0xe9cb50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step28692 : Forces 15 137 14 [1,3,0,10,0,11,5,13,7,12,0,9,6,2] [] Required := by
  refine priced 10004 [(323,p 0xe9cb50e5a45ad02d672641483c718838c2),(752,p 0x3a62d42d691e314824418820c2),(215,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step28693 : Forces 15 137 14 [1,3,0,10,0,11,5,0,7,12,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17406 : Forces 15 137 13 [1,3,0,10,0,11,5,0,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step28689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28690⟩, True.intro⟩, step28691⟩, True.intro⟩, True.intro⟩, step28692⟩, True.intro⟩, True.intro⟩, step28693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17407 : Forces 15 137 13 [1,3,0,10,0,11,5,0,7,0,12,9,6,2] [] Required := by
  refine priced 25 [(1,p 0x1d31492a520e25061e39482c418820c2),(1,p 0x192d492a4a0e21061e314824418820c2),(1,p 0x172d492a4a0e21061e314824418820c2),(1,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8400 : Forces 15 137 12 [1,3,0,10,0,11,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step17402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17403⟩, True.intro⟩, step17404⟩, True.intro⟩, True.intro⟩, step17405⟩, True.intro⟩, step17406⟩, step17407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8401 : Forces 15 137 12 [1,3,0,10,0,0,5,11,7,0,0,9,6,2] [] Required := by
  refine priced 10000 [(463,p 0x75d314916a40a51c9a239482c518828c2),(278,p 0x7592d4914a40a51c9a239482c518828c2),(370,p 0x7572d4914a40a51c99e314824418820c2),(370,p 0x1954a52479629481c318818c2)] ?_
  decide +kernel

theorem step17408 : Forces 15 137 13 [1,3,0,10,0,0,5,0,7,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17409 : Forces 15 137 13 [1,3,12,10,0,0,5,0,7,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17410 : Forces 15 137 13 [1,3,0,10,12,0,5,0,7,11,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step17411 : Forces 15 137 13 [1,3,0,10,0,12,5,0,7,11,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step17412 : Forces 15 137 13 [1,3,0,10,0,0,5,12,7,11,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17413 : Forces 15 137 13 [1,3,0,10,0,0,5,0,7,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8402 : Forces 15 137 12 [1,3,0,10,0,0,5,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step17408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17409⟩, True.intro⟩, step17410⟩, step17411⟩, True.intro⟩, step17412⟩, True.intro⟩, True.intro⟩, step17413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8403 : Forces 15 137 12 [1,3,0,10,0,0,5,0,7,0,11,9,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step3646 : Forces 15 137 11 [1,3,0,10,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step8397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8398⟩, True.intro⟩, step8399⟩, step8400⟩, True.intro⟩, step8401⟩, True.intro⟩, step8402⟩, step8403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8404 : Forces 15 137 12 [1,3,0,0,10,0,5,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8405 : Forces 15 137 12 [1,3,11,0,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8406 : Forces 15 137 12 [1,3,0,11,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step8407 : Forces 15 137 12 [1,3,0,0,10,11,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x75d31492a520e250610828f2c518828c2),(834,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step8408 : Forces 15 137 12 [1,3,0,0,10,0,5,11,7,0,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8409 : Forces 15 137 12 [1,3,0,0,10,0,5,0,7,11,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8410 : Forces 15 137 12 [1,3,0,0,10,0,5,0,7,0,11,9,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3a62925ca41c990628f34518828c2),(715,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3647 : Forces 15 137 11 [1,3,0,0,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step8404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8405⟩, step8406⟩, True.intro⟩, step8407⟩, True.intro⟩, step8408⟩, True.intro⟩, step8409⟩, step8410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3648 : Forces 15 137 11 [1,3,0,0,0,10,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step3649 : Forces 15 137 11 [1,3,0,0,0,0,5,10,7,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step3650 : Forces 15 137 11 [1,3,0,0,0,0,5,0,7,10,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step3651 : Forces 15 137 11 [1,3,0,0,0,0,5,0,7,0,10,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74d524a92839344f2c518828c2),(476,p 0x64b52499283913cd24418820c2),(953,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step1889 : Forces 15 137 10 [1,3,0,0,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step3644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3645⟩, step3646⟩, step3647⟩, step3648⟩, True.intro⟩, step3649⟩, True.intro⟩, step3650⟩, step3651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1890 : Forces 15 137 10 [1,3,0,0,0,0,5,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32b94839344f34518828c2),(2,p 0x75d2d6a2ea9283913cd24418820c2),(2,p 0x1d2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
