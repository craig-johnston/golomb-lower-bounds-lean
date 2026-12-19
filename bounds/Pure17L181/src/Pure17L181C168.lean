import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75586 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,7,0,10,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step75587 : Forces 17 181 15 [1,3,14,12,0,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step75588 : Forces 17 181 15 [1,3,0,12,14,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8cae520e4c8314398834518828c2),(1,p 0xb5ac990840631818c6)] ?_
  decide +kernel

theorem step94843 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step94844 : Forces 17 181 16 [1,3,15,12,0,14,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x84e6b0c98b51754941c420c3c62902946)] ?_
  decide +kernel

theorem step94845 : Forces 17 181 16 [1,3,0,12,15,14,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(417,p 0x2141ac4282d4659310714830a41442083c718838c2),(416,p 0x8506b0c98b51954a41c420c2c518828c2)] ?_
  decide +kernel

theorem step119564 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119565 : Forces 17 181 17 [1,3,16,12,0,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d45ca4a04a4e3c62902946)] ?_
  decide +kernel

theorem step119566 : Forces 17 181 17 [1,3,0,12,16,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(556,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(555,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step119567 : Forces 17 181 17 [1,3,0,12,0,14,9,15,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step119568 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step119569 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,7,0,10,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step94846 : Forces 17 181 16 [1,3,0,12,0,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119565⟩, True.intro⟩, step119566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119567⟩, True.intro⟩, step119568⟩, True.intro⟩, step119569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119570 : Forces 17 181 17 [1,3,0,12,0,14,9,0,15,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step119571 : Forces 17 181 17 [1,3,16,12,0,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x42735864c5a85ad254941c420c3c62902946)] ?_
  decide +kernel

theorem step119572 : Forces 17 181 17 [1,3,0,12,16,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step119573 : Forces 17 181 17 [1,3,0,12,0,14,9,16,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(667,p 0x4283586cc5a862d22d682239482c518828c2),(666,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step119574 : Forces 17 181 17 [1,3,0,12,0,14,9,0,15,7,16,10,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step119575 : Forces 17 181 17 [1,3,0,12,0,14,9,0,15,7,0,10,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step94847 : Forces 17 181 16 [1,3,0,12,0,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119571⟩, True.intro⟩, step119572⟩, True.intro⟩, True.intro⟩, step119573⟩, True.intro⟩, True.intro⟩, step119574⟩, True.intro⟩, step119575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119576 : Forces 17 181 17 [1,3,0,12,0,14,9,0,0,7,15,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step119577 : Forces 17 181 17 [1,3,16,12,0,14,9,0,0,7,15,10,0,5,6,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step119578 : Forces 17 181 17 [1,3,0,12,16,14,9,0,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 41 [(2,p 0x10a0d6106ac8354659310714830941442083c718838c2),(1,p 0x2141ac1ad59954a41c420c2c518828c2),(2,p 0x4c842018c6)] ?_
  decide +kernel

theorem step119579 : Forces 17 181 17 [1,3,0,12,0,14,9,16,0,7,15,10,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step119580 : Forces 17 181 17 [1,3,0,12,0,14,9,0,16,7,15,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step119581 : Forces 17 181 17 [1,3,0,12,0,14,9,0,0,7,15,10,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step94848 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,7,15,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119577⟩, True.intro⟩, step119578⟩, True.intro⟩, True.intro⟩, step119579⟩, step119580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94849 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,7,0,10,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step75589 : Forces 17 181 15 [1,3,0,12,0,14,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94844⟩, True.intro⟩, step94845⟩, True.intro⟩, True.intro⟩, step94846⟩, step94847⟩, True.intro⟩, step94848⟩, True.intro⟩, step94849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94850 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step94851 : Forces 17 181 16 [1,3,15,12,0,0,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(476,p 0x2141ac3662d45ca4a04a4e44f18a40a51852882942),(953,p 0x2139ac3262d45494a089a2948),(3333,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step94852 : Forces 17 181 16 [1,3,0,12,15,0,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step119582 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119583 : Forces 17 181 17 [1,3,16,12,0,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d45ca4a04a4e3c62902946)] ?_
  decide +kernel

theorem step119584 : Forces 17 181 17 [1,3,0,12,16,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(556,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(555,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step119585 : Forces 17 181 17 [1,3,0,12,0,15,9,14,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step119586 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step119587 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,7,0,10,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step94853 : Forces 17 181 16 [1,3,0,12,0,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119583⟩, True.intro⟩, step119584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119585⟩, True.intro⟩, step119586⟩, True.intro⟩, step119587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94854 : Forces 17 181 16 [1,3,0,12,0,0,9,14,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(152,p 0x10a0d61d356a18b48b5a09a239482c518828c2),(606,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(151,p 0x10a0d61b316a18b48b5a099e31482c518828c2),(303,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step119588 : Forces 17 181 17 [1,3,0,12,0,0,9,14,0,7,15,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step119589 : Forces 17 181 17 [1,3,16,12,0,0,9,14,0,7,15,10,0,5,6,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step119590 : Forces 17 181 17 [1,3,0,12,16,0,9,14,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 9996 [(263,p 0x10a0d6106ac835464c4a05a4e54831441883c618830c2),(526,p 0x10a0d60e6ac6b5464b4a0524e44831439882c518828c2),(1843,p 0x12948631818c6)] ?_
  decide +kernel

theorem step119591 : Forces 17 181 17 [1,3,0,12,0,16,9,14,0,7,15,10,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step119592 : Forces 17 181 17 [1,3,0,12,0,0,9,14,16,7,15,10,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step119593 : Forces 17 181 17 [1,3,0,12,0,0,9,14,0,7,15,10,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step94855 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,7,15,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119589⟩, True.intro⟩, step119590⟩, step119591⟩, True.intro⟩, True.intro⟩, step119592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94856 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,7,0,10,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step75590 : Forces 17 181 15 [1,3,0,12,0,0,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94851⟩, True.intro⟩, step94852⟩, step94853⟩, True.intro⟩, True.intro⟩, step94854⟩, True.intro⟩, step94855⟩, True.intro⟩, step94856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75591 : Forces 17 181 15 [1,3,0,12,0,0,9,0,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 10001 [(227,p 0x42835874d5a862d25ca41c9a239482c518828c2),(341,p 0x42835874d5a862d25ca41c99e39482c518828c2),(227,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(114,p 0x4283586cc5a862d254a41c89e39482c518828c2),(114,p 0x42735864c5a85ad254941c89e294824418820c2),(1136,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step75592 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,7,14,10,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x42835841ab20d51964b41caa241483c618830c2),(357,p 0x42835839ab1ad5195ca41c99e39482c518828c2),(357,p 0x6b5a55121071e294a1c318818c2),(1072,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step75593 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,7,0,10,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step58592 : Forces 17 181 14 [1,3,0,12,0,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step75586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75587⟩, True.intro⟩, step75588⟩, step75589⟩, True.intro⟩, step75590⟩, step75591⟩, True.intro⟩, step75592⟩, True.intro⟩, step75593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35165 : Forces 17 181 13 [1,3,0,12,0,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58592
  decide +kernel

theorem step75594 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,7,0,10,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step75595 : Forces 17 181 15 [1,3,14,0,12,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step75596 : Forces 17 181 15 [1,3,0,14,12,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8cae520e4c8314398834518828c2),(1,p 0xb5ac990840631818c6)] ?_
  decide +kernel

theorem step94857 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step94858 : Forces 17 181 16 [1,3,15,0,12,14,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d619316a2ea92838841868a41842082102),(1,p 0xe6b4c96b51544841c2108),(2,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step94859 : Forces 17 181 16 [1,3,0,15,12,14,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(417,p 0x2141ac4282d4659310714830a41442083c718838c2),(416,p 0x8506b0c98b51954a41c420c2c518828c2)] ?_
  decide +kernel

theorem step119594 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step149963 : Forces 17 181 18 [1,3,16,0,12,14,9,15,0,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step149964 : Forces 17 181 18 [1,3,16,17,12,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step149965 : Forces 17 181 18 [1,3,16,0,12,14,9,15,17,7,0,10,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step149966 : Forces 17 181 18 [1,3,16,0,12,14,9,15,0,7,17,10,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step149967 : Forces 17 181 18 [1,3,16,0,12,14,9,15,0,7,0,10,17,5,6,2] [] Required := by
  refine collision 5 8 11 15 38 ?_
  decide +kernel

theorem step119595 : Forces 17 181 17 [1,3,16,0,12,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149965⟩, True.intro⟩, step149966⟩, True.intro⟩, step149967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119596 : Forces 17 181 17 [1,3,0,16,12,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(556,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(555,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step119597 : Forces 17 181 17 [1,3,0,0,12,14,9,15,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step119598 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step119599 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step94860 : Forces 17 181 16 [1,3,0,0,12,14,9,15,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119595⟩, step119596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119597⟩, True.intro⟩, step119598⟩, True.intro⟩, step119599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119600 : Forces 17 181 17 [1,3,0,0,12,14,9,0,15,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step149968 : Forces 17 181 18 [1,3,16,0,12,14,9,0,15,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step149969 : Forces 17 181 18 [1,3,16,17,12,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948388418420a),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step149970 : Forces 17 181 18 [1,3,16,0,12,14,9,17,15,7,0,10,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step149971 : Forces 17 181 18 [1,3,16,0,12,14,9,0,15,7,17,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step149972 : Forces 17 181 18 [1,3,16,0,12,14,9,0,15,7,0,10,17,5,6,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step119601 : Forces 17 181 17 [1,3,16,0,12,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149970⟩, True.intro⟩, True.intro⟩, step149971⟩, True.intro⟩, step149972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119602 : Forces 17 181 17 [1,3,0,16,12,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step149973 : Forces 17 181 18 [1,3,0,0,12,14,9,16,15,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step170374 : Forces 17 181 19 [1,3,17,0,12,14,9,16,15,7,0,10,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step170375 : Forces 17 181 19 [1,3,17,18,12,14,9,16,15,7,0,10,0,5,6,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step170376 : Forces 17 181 19 [1,3,17,0,12,14,9,16,15,7,18,10,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step170377 : Forces 17 181 19 [1,3,17,0,12,14,9,16,15,7,0,10,18,5,6,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step149974 : Forces 17 181 18 [1,3,17,0,12,14,9,16,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step170374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170376⟩, True.intro⟩, step170377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149975 : Forces 17 181 18 [1,3,0,17,12,14,9,16,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step149976 : Forces 17 181 18 [1,3,0,0,12,14,9,16,15,7,17,10,0,5,6,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step149977 : Forces 17 181 18 [1,3,0,0,12,14,9,16,15,7,0,10,17,5,6,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step119603 : Forces 17 181 17 [1,3,0,0,12,14,9,16,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149974⟩, step149975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149976⟩, True.intro⟩, step149977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119604 : Forces 17 181 17 [1,3,0,0,12,14,9,0,15,7,16,10,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step119605 : Forces 17 181 17 [1,3,0,0,12,14,9,0,15,7,0,10,16,5,6,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step94861 : Forces 17 181 16 [1,3,0,0,12,14,9,0,15,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119601⟩, step119602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119603⟩, True.intro⟩, True.intro⟩, step119604⟩, True.intro⟩, step119605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94862 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 17 [(1,p 0x2141ac20d5906a8db2620e29061482913c718838c2)] ?_
  decide +kernel

theorem step94863 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,7,0,10,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75597 : Forces 17 181 15 [1,3,0,0,12,14,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94858⟩, step94859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94860⟩, step94861⟩, True.intro⟩, step94862⟩, True.intro⟩, step94863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94864 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,7,0,10,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step94865 : Forces 17 181 16 [1,3,15,0,12,0,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(1,p 0x1ad6972d6a1294863182108),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step94866 : Forces 17 181 16 [1,3,0,15,12,0,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step119606 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,7,0,10,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step149978 : Forces 17 181 18 [1,3,16,0,12,15,9,14,0,7,0,10,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step149979 : Forces 17 181 18 [1,3,16,17,12,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step149980 : Forces 17 181 18 [1,3,16,0,12,15,9,14,17,7,0,10,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step149981 : Forces 17 181 18 [1,3,16,0,12,15,9,14,0,7,17,10,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step149982 : Forces 17 181 18 [1,3,16,0,12,15,9,14,0,7,0,10,17,5,6,2] [] Required := by
  refine collision 5 8 11 15 38 ?_
  decide +kernel

theorem step119607 : Forces 17 181 17 [1,3,16,0,12,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step149978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149980⟩, True.intro⟩, step149981⟩, True.intro⟩, step149982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119608 : Forces 17 181 17 [1,3,0,16,12,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 10000 [(556,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(555,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step119609 : Forces 17 181 17 [1,3,0,0,12,15,9,14,16,7,0,10,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step119610 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,7,16,10,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step119611 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,7,0,10,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step94867 : Forces 17 181 16 [1,3,0,0,12,15,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step119606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119607⟩, step119608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119609⟩, True.intro⟩, step119610⟩, True.intro⟩, step119611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94868 : Forces 17 181 16 [1,3,0,0,12,0,9,14,15,7,0,10,0,5,6,2] [] Required := by
  refine priced 99 [(1,p 0x2141ac4272d4316918b40b59ca92628f34518828c2),(2,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(5,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(8,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step94869 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,7,15,10,0,5,6,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(513,p 0x2141ac1cd58d6a8c96940a49c990628f2c518828c2),(513,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step94870 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,7,0,10,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step75598 : Forces 17 181 15 [1,3,0,0,12,0,9,14,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step94864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94865⟩, step94866⟩, True.intro⟩, step94867⟩, True.intro⟩, True.intro⟩, step94868⟩, True.intro⟩, step94869⟩, True.intro⟩, step94870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75599 : Forces 17 181 15 [1,3,0,0,12,0,9,0,14,7,0,10,0,5,6,2] [] Required := by
  refine priced 9996 [(123,p 0x4283588505a872d264c41ca9462913c718838c2),(371,p 0x42835874d5a862d25ca41c990628f2c518828c2),(370,p 0x42835874c5a862d25ca41c990628f2c518828c2),(494,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step75600 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,7,14,10,0,5,6,2] [] Required := by
  refine priced 9996 [(256,p 0x42835841ab20d51b64c41ca9462913c718838c2),(513,p 0x42835839ab1ad5195ca41c990628f2c518828c2),(513,p 0x1321080c63091c318818c2)] ?_
  decide +kernel

theorem step75601 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,7,0,10,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step58593 : Forces 17 181 14 [1,3,0,0,12,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step75594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75595⟩, step75596⟩, True.intro⟩, step75597⟩, True.intro⟩, step75598⟩, step75599⟩, True.intro⟩, step75600⟩, True.intro⟩, step75601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35166 : Forces 17 181 13 [1,3,0,0,12,0,9,0,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58593
  decide +kernel

end Pure17L181
