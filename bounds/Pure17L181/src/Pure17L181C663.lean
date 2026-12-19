import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24764 : Forces 17 181 12 [1,3,0,0,0,0,8,0,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step24765 : Forces 17 181 12 [1,3,11,0,0,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step45892 : Forces 17 181 13 [1,3,0,11,0,0,8,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step45893 : Forces 17 181 13 [1,3,12,11,0,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step45894 : Forces 17 181 13 [1,3,0,11,12,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(114,p 0x4283588505a8db2620e5ca31441883c718838c2),(418,p 0x42835874d5a8cae520e4c8314398834518828c2),(343,p 0x4283586cc5a8cae520e448314398834518828c2),(76,p 0x426b5864c5a8cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step66485 : Forces 17 181 14 [1,3,0,11,0,12,8,0,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step66486 : Forces 17 181 14 [1,3,13,11,0,12,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66487 : Forces 17 181 14 [1,3,0,11,13,12,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step103522 : Forces 17 181 16 [1,3,0,11,0,12,8,13,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103523 : Forces 17 181 16 [1,3,15,11,0,12,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step103524 : Forces 17 181 16 [1,3,0,11,15,12,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103525 : Forces 17 181 16 [1,3,0,11,0,12,8,13,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103526 : Forces 17 181 16 [1,3,0,11,0,12,8,13,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103527 : Forces 17 181 16 [1,3,0,11,0,12,8,13,0,6,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82540 : Forces 17 181 15 [1,3,0,11,0,12,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103523⟩, True.intro⟩, step103524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103525⟩, True.intro⟩, step103526⟩, True.intro⟩, step103527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66488 : Forces 17 181 14 [1,3,0,11,0,12,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82540
  decide +kernel

theorem step66489 : Forces 17 181 14 [1,3,0,11,0,12,8,0,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0x2141ac4282d4396932620e2d062641483c718838c2),(666,p 0x2141ac3662d431692e520e25061e39482c518828c2),(167,p 0x2139ac3262d431692a4a0e21061e314824418820c2),(167,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step66490 : Forces 17 181 14 [1,3,0,11,0,12,8,0,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 10002 [(510,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(117,p 0x84e6b0baa420e21061a294824418820c2),(98,p 0x3a6b585d321071a294824418820c2),(79,p 0xe9ad61544841c294a24418820c2),(98,p 0x1ad69544841c294a24418820c2)] ?_
  decide +kernel

theorem step66491 : Forces 17 181 14 [1,3,0,11,0,12,8,0,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step45895 : Forces 17 181 13 [1,3,0,11,0,12,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66486⟩, True.intro⟩, step66487⟩, True.intro⟩, True.intro⟩, step66488⟩, step66489⟩, True.intro⟩, step66490⟩, True.intro⟩, step66491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66492 : Forces 17 181 14 [1,3,0,11,0,0,8,12,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step66493 : Forces 17 181 14 [1,3,13,11,0,0,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66494 : Forces 17 181 14 [1,3,0,11,13,0,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step103528 : Forces 17 181 16 [1,3,0,11,0,13,8,12,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103529 : Forces 17 181 16 [1,3,15,11,0,13,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step103530 : Forces 17 181 16 [1,3,0,11,15,13,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103531 : Forces 17 181 16 [1,3,0,11,0,13,8,12,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103532 : Forces 17 181 16 [1,3,0,11,0,13,8,12,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103533 : Forces 17 181 16 [1,3,0,11,0,13,8,12,0,6,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82541 : Forces 17 181 15 [1,3,0,11,0,13,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103529⟩, True.intro⟩, step103530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103531⟩, True.intro⟩, step103532⟩, True.intro⟩, step103533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66495 : Forces 17 181 14 [1,3,0,11,0,13,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82541
  decide +kernel

theorem step66496 : Forces 17 181 14 [1,3,0,11,0,0,8,12,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66497 : Forces 17 181 14 [1,3,0,11,0,0,8,12,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step66498 : Forces 17 181 14 [1,3,0,11,0,0,8,12,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step45896 : Forces 17 181 13 [1,3,0,11,0,0,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66493⟩, True.intro⟩, step66494⟩, step66495⟩, True.intro⟩, True.intro⟩, step66496⟩, True.intro⟩, step66497⟩, True.intro⟩, step66498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45897 : Forces 17 181 13 [1,3,0,11,0,0,8,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 9998 [(139,p 0x4283588505a872d264c41cbaa41483c718838c2),(116,p 0x4283586cd5a862d25ca41caa2394834518828c2),(487,p 0x4283586cd5a862d25ca41c99e39482c518828c2),(116,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(70,p 0x42735864c5a862d254a41c89e314824418820c2),(302,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step45898 : Forces 17 181 13 [1,3,0,11,0,0,8,0,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10007 [(354,p 0x42835841ab20d51b64c41cba641483c718838c2),(151,p 0x42835841ab1cd51964b41c9a2394834518828c2),(51,p 0x42835839ab1ad5195cb41c99e39482c518828c2),(50,p 0x42835835ab1ad5195cb41c99e39482c518828c2),(51,p 0x42835835ab1ad5195ca41c89e39482c518828c2),(303,p 0x1ad69544841c796294824418820c2)] ?_
  decide +kernel

theorem step45899 : Forces 17 181 13 [1,3,0,11,0,0,8,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step24766 : Forces 17 181 12 [1,3,0,11,0,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45893⟩, True.intro⟩, step45894⟩, step45895⟩, True.intro⟩, step45896⟩, step45897⟩, True.intro⟩, step45898⟩, True.intro⟩, step45899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45900 : Forces 17 181 13 [1,3,0,0,11,0,8,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step45901 : Forces 17 181 13 [1,3,12,0,11,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step45902 : Forces 17 181 13 [1,3,0,12,11,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(114,p 0x4283588505a8db2620e5ca31441883c718838c2),(418,p 0x42835874d5a8cae520e4c8314398834518828c2),(343,p 0x4283586cc5a8cae520e448314398834518828c2),(76,p 0x426b5864c5a8cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step45903 : Forces 17 181 13 [1,3,0,0,11,12,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(457,p 0x4283588505a8db25a0e29061482913c718838c2),(45,p 0x42835874d5a8cae520e290612828f2c518828c2),(137,p 0x4283586cc5a8baa520e250610828f2c518828c2),(411,p 0x6b5a2d6b2a89083891c318818c2),(92,p 0x6b5a2d6b2a42101c318818c2)] ?_
  decide +kernel

theorem step66499 : Forces 17 181 14 [1,3,0,0,11,0,8,12,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step66500 : Forces 17 181 14 [1,3,13,0,11,0,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66501 : Forces 17 181 14 [1,3,0,13,11,0,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step66502 : Forces 17 181 14 [1,3,0,0,11,13,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(382,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(205,p 0x10a0d61b316a2e5250292712930f2c518828c2),(59,p 0x10a0d619316a2e5250292712930d2c418820c2),(29,p 0x8506b0c98b515292814938d2c418820c2),(59,p 0x8506b0c98b515292814938d24418820c2),(485,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66503 : Forces 17 181 14 [1,3,0,0,11,0,8,12,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac366ad4316918b40b59ca92628f2c518828c2),(702,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(175,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step66504 : Forces 17 181 14 [1,3,0,0,11,0,8,12,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 10000 [(300,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac1cd58d6a8c98940b49c890628f2c518828c2),(331,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(30,p 0x2141ac1ad58d6a8c96940a49c890628d2c518828c2),(60,p 0x109ed60d6acc96940a49c890628d2c518828c2),(480,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step66505 : Forces 17 181 14 [1,3,0,0,11,0,8,12,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step45904 : Forces 17 181 13 [1,3,0,0,11,0,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66500⟩, step66501⟩, True.intro⟩, step66502⟩, True.intro⟩, True.intro⟩, step66503⟩, True.intro⟩, step66504⟩, True.intro⟩, step66505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45905 : Forces 17 181 13 [1,3,0,0,11,0,8,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x4283588505a872d264c41ca9462913c718838c2),(6,p 0x4283586cd5a862d25ca41c990628f2c518828c2),(1,p 0x35ad16b58842078c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step45906 : Forces 17 181 13 [1,3,0,0,11,0,8,0,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10001 [(333,p 0x42835841ab20d51b64c41cb9462913c718838c2),(334,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(333,p 0x6b5a55121070c630b1c318818c2),(333,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step45907 : Forces 17 181 13 [1,3,0,0,11,0,8,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step24767 : Forces 17 181 12 [1,3,0,0,11,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45901⟩, step45902⟩, True.intro⟩, step45903⟩, True.intro⟩, step45904⟩, step45905⟩, True.intro⟩, step45906⟩, True.intro⟩, step45907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45908 : Forces 17 181 13 [1,3,0,0,0,11,8,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step45909 : Forces 17 181 13 [1,3,12,0,0,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66506 : Forces 17 181 14 [1,3,0,12,0,11,8,0,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step66507 : Forces 17 181 14 [1,3,13,12,0,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66508 : Forces 17 181 14 [1,3,0,12,13,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step103534 : Forces 17 181 16 [1,3,0,12,0,11,8,13,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103535 : Forces 17 181 16 [1,3,15,12,0,11,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step103536 : Forces 17 181 16 [1,3,0,12,15,11,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103537 : Forces 17 181 16 [1,3,0,12,0,11,8,13,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103538 : Forces 17 181 16 [1,3,0,12,0,11,8,13,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103539 : Forces 17 181 16 [1,3,0,12,0,11,8,13,0,6,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82542 : Forces 17 181 15 [1,3,0,12,0,11,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103535⟩, True.intro⟩, step103536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103537⟩, True.intro⟩, step103538⟩, True.intro⟩, step103539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66509 : Forces 17 181 14 [1,3,0,12,0,11,8,13,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82542
  decide +kernel

theorem step66510 : Forces 17 181 14 [1,3,0,12,0,11,8,0,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66511 : Forces 17 181 14 [1,3,0,12,0,11,8,0,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66512 : Forces 17 181 14 [1,3,0,12,0,11,8,0,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step45910 : Forces 17 181 13 [1,3,0,12,0,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66507⟩, True.intro⟩, step66508⟩, True.intro⟩, True.intro⟩, step66509⟩, step66510⟩, True.intro⟩, step66511⟩, True.intro⟩, step66512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45911 : Forces 17 181 13 [1,3,0,0,12,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(457,p 0x4283588505a8db25a0e29061482913c718838c2),(45,p 0x42835874d5a8cae520e290612828f2c518828c2),(137,p 0x4283586cc5a8baa520e250610828f2c518828c2),(411,p 0x6b5a2d6b2a89083891c318818c2),(92,p 0x6b5a2d6b2a42101c318818c2)] ?_
  decide +kernel

theorem step66513 : Forces 17 181 14 [1,3,0,0,0,11,8,12,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66514 : Forces 17 181 14 [1,3,13,0,0,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step103540 : Forces 17 181 16 [1,3,0,13,0,11,8,12,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103541 : Forces 17 181 16 [1,3,15,13,0,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step103542 : Forces 17 181 16 [1,3,0,13,15,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103543 : Forces 17 181 16 [1,3,0,13,0,11,8,12,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103544 : Forces 17 181 16 [1,3,0,13,0,11,8,12,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103545 : Forces 17 181 16 [1,3,0,13,0,11,8,12,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82543 : Forces 17 181 15 [1,3,0,13,0,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103541⟩, True.intro⟩, step103542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103543⟩, True.intro⟩, step103544⟩, True.intro⟩, step103545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66515 : Forces 17 181 14 [1,3,0,13,0,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82543
  decide +kernel

theorem step66516 : Forces 17 181 14 [1,3,0,0,13,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(382,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(205,p 0x10a0d61b316a2e5250292712930f2c518828c2),(59,p 0x10a0d619316a2e5250292712930d2c418820c2),(29,p 0x8506b0c98b515292814938d2c418820c2),(59,p 0x8506b0c98b515292814938d24418820c2),(485,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66517 : Forces 17 181 14 [1,3,0,0,0,11,8,12,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66518 : Forces 17 181 14 [1,3,0,0,0,11,8,12,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66519 : Forces 17 181 14 [1,3,0,0,0,11,8,12,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step45912 : Forces 17 181 13 [1,3,0,0,0,11,8,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66514⟩, step66515⟩, step66516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66517⟩, True.intro⟩, step66518⟩, True.intro⟩, step66519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45913 : Forces 17 181 13 [1,3,0,0,0,11,8,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 9996 [(78,p 0x4283588505a872d264c41c5a0c5513c718838c2),(157,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(79,p 0x4283586cd5a862d25ca41c520c44f2c518828c2),(313,p 0x4283586cd5a862d25ca41c520c3cf2c518828c2),(79,p 0x4283586cd5a862d254a41c4a0c3cf2c518828c2),(78,p 0x4283586cc5a862d254a41c4a0c3cf2c518828c2),(510,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step45914 : Forces 17 181 13 [1,3,0,0,0,11,8,0,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10007 [(90,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(360,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(91,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(90,p 0xd6b4aa2420e2c91c318818c2),(180,p 0xd6b49a2420e2c91c318818c2),(450,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step45915 : Forces 17 181 13 [1,3,0,0,0,11,8,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step24768 : Forces 17 181 12 [1,3,0,0,0,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45909⟩, step45910⟩, step45911⟩, True.intro⟩, True.intro⟩, step45912⟩, step45913⟩, True.intro⟩, step45914⟩, True.intro⟩, step45915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45916 : Forces 17 181 13 [1,3,0,0,0,0,8,11,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step45917 : Forces 17 181 13 [1,3,12,0,0,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66520 : Forces 17 181 14 [1,3,0,12,0,0,8,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step66521 : Forces 17 181 14 [1,3,13,12,0,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66522 : Forces 17 181 14 [1,3,0,12,13,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step103546 : Forces 17 181 16 [1,3,0,12,0,13,8,11,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103547 : Forces 17 181 16 [1,3,15,12,0,13,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step103548 : Forces 17 181 16 [1,3,0,12,15,13,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103549 : Forces 17 181 16 [1,3,0,12,0,13,8,11,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103550 : Forces 17 181 16 [1,3,0,12,0,13,8,11,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103551 : Forces 17 181 16 [1,3,0,12,0,13,8,11,0,6,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82544 : Forces 17 181 15 [1,3,0,12,0,13,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103547⟩, True.intro⟩, step103548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103549⟩, True.intro⟩, step103550⟩, True.intro⟩, step103551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66523 : Forces 17 181 14 [1,3,0,12,0,13,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82544
  decide +kernel

theorem step66524 : Forces 17 181 14 [1,3,0,12,0,0,8,11,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66525 : Forces 17 181 14 [1,3,0,12,0,0,8,11,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66526 : Forces 17 181 14 [1,3,0,12,0,0,8,11,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step45918 : Forces 17 181 13 [1,3,0,12,0,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66521⟩, True.intro⟩, step66522⟩, step66523⟩, True.intro⟩, True.intro⟩, step66524⟩, True.intro⟩, step66525⟩, True.intro⟩, step66526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66527 : Forces 17 181 14 [1,3,0,0,12,0,8,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step66528 : Forces 17 181 14 [1,3,13,0,12,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66529 : Forces 17 181 14 [1,3,0,13,12,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step66530 : Forces 17 181 14 [1,3,0,0,12,13,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(382,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(205,p 0x10a0d61b316a2e5250292712930f2c518828c2),(59,p 0x10a0d619316a2e5250292712930d2c418820c2),(29,p 0x8506b0c98b515292814938d2c418820c2),(59,p 0x8506b0c98b515292814938d24418820c2),(485,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66531 : Forces 17 181 14 [1,3,0,0,12,0,8,11,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66532 : Forces 17 181 14 [1,3,0,0,12,0,8,11,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66533 : Forces 17 181 14 [1,3,0,0,12,0,8,11,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step45919 : Forces 17 181 13 [1,3,0,0,12,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66528⟩, step66529⟩, True.intro⟩, step66530⟩, True.intro⟩, True.intro⟩, step66531⟩, True.intro⟩, step66532⟩, True.intro⟩, step66533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66534 : Forces 17 181 14 [1,3,0,0,0,12,8,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66535 : Forces 17 181 14 [1,3,13,0,0,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step103552 : Forces 17 181 16 [1,3,0,13,0,12,8,11,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103553 : Forces 17 181 16 [1,3,15,13,0,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step103554 : Forces 17 181 16 [1,3,0,13,15,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103555 : Forces 17 181 16 [1,3,0,13,0,12,8,11,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103556 : Forces 17 181 16 [1,3,0,13,0,12,8,11,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103557 : Forces 17 181 16 [1,3,0,13,0,12,8,11,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82545 : Forces 17 181 15 [1,3,0,13,0,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103553⟩, True.intro⟩, step103554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103555⟩, True.intro⟩, step103556⟩, True.intro⟩, step103557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66536 : Forces 17 181 14 [1,3,0,13,0,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82545
  decide +kernel

theorem step66537 : Forces 17 181 14 [1,3,0,0,13,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(382,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(205,p 0x10a0d61b316a2e5250292712930f2c518828c2),(59,p 0x10a0d619316a2e5250292712930d2c418820c2),(29,p 0x8506b0c98b515292814938d2c418820c2),(59,p 0x8506b0c98b515292814938d24418820c2),(485,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66538 : Forces 17 181 14 [1,3,0,0,0,12,8,11,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66539 : Forces 17 181 14 [1,3,0,0,0,12,8,11,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66540 : Forces 17 181 14 [1,3,0,0,0,12,8,11,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step45920 : Forces 17 181 13 [1,3,0,0,0,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66535⟩, step66536⟩, step66537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66538⟩, True.intro⟩, step66539⟩, True.intro⟩, step66540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45921 : Forces 17 181 13 [1,3,0,0,0,0,8,11,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 34 [(1,p 0x42835884d5a862d2316816b3954cf34618830c2),(1,p 0x2141ac3a6ad4316916b41344f34518828c2),(2,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step45922 : Forces 17 181 13 [1,3,0,0,0,0,8,11,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 9997 [(526,p 0x42835841ab20d51b31281893974d13c618830c2),(1053,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step45923 : Forces 17 181 13 [1,3,0,0,0,0,8,11,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step24769 : Forces 17 181 12 [1,3,0,0,0,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45917⟩, step45918⟩, step45919⟩, step45920⟩, True.intro⟩, True.intro⟩, step45921⟩, True.intro⟩, step45922⟩, True.intro⟩, step45923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24770 : Forces 17 181 12 [1,3,0,0,0,0,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 9996 [(123,p 0x8506b10a0b50e5a4c9883975513c718838c2),(124,p 0x8506b0d9ab50c5a4b94839544f2c518828c2),(370,p 0x8506b0d9ab50c5a4b94839344f2c518828c2),(124,p 0x8506b0d9ab50c5a4b9483933cf2c518828c2),(123,p 0x8506b0d98b50c5a4b9483933cf2c518828c2),(371,p 0x1ad6972d6a10840f2c91c318818c2),(123,p 0x6b5a2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step24771 : Forces 17 181 12 [1,3,0,0,0,0,8,0,0,6,11,10,0,9,5,2] [] Required := by
  refine priced 10006 [(180,p 0x8506b0835641aa36c9883975513c718838c2),(361,p 0x8506b0835641aa32c98839545134618830c2),(270,p 0x1d35ac2e990838f34b24418820c2),(90,p 0x35ad2a890838f2cb1c318818c2),(90,p 0xd6b4a90840d2c91c318818c2),(180,p 0xd6b4990840d2c91c318818c2),(90,p 0x990840d2c91c318818c2)] ?_
  decide +kernel

theorem step24772 : Forces 17 181 12 [1,3,0,0,0,0,8,0,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step10141 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step24764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24765⟩, step24766⟩, step24767⟩, step24768⟩, True.intro⟩, step24769⟩, step24770⟩, True.intro⟩, step24771⟩, True.intro⟩, step24772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10142 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 10000 [(213,p 0x85d356a32b96839344f34518828c2),(213,p 0x85d356a32b94839344f34518828c2),(212,p 0x85d356a2eb94839344f2c518828c2),(426,p 0x75b316a2ea9283913cd24418820c2),(213,p 0x6592d6a2a890838f34b1c318818c2),(212,p 0x6572d6a2a890838f3491c318818c2)] ?_
  decide +kernel

theorem step3629 : Forces 17 181 10 [1,3,0,0,0,0,0,8,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x861861356a3262505d54cf34618830c2),(4,p 0x861861356a325a505d544f34618830c2),(12,p 0x86185d356a325a5055344f34518828c2),(8,p 0x8616d9316a2e52504d13cb24418820c2),(4,p 0x216d964b5a8525244f3491c318818c2),(2,p 0x85b64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10143 : Forces 17 181 11 [1,3,9,0,0,0,0,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51931282eaa678c41862083102),(4,p 0x430c309ab5192d282eaa278c41862083102),(12,p 0x430c2e9ab5192d282a9a278c41852082902),(8,p 0x430b6c98b51729282689e58841842082102),(4,p 0x10b6cb25ad429292279a2108),(2,p 0x42db25ad625291e6962108)] ?_
  decide +kernel

theorem step10144 : Forces 17 181 11 [1,3,9,10,0,0,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(645,p 0x2186174d5a8c9694154d11ca40c51852882942),(161,p 0x2185d6cc5a8c96941344d18a40a51852882942),(484,p 0x42db6c96b51529282289a2948),(323,p 0x10b6c96b5894a479a294a),(484,p 0x6b5a2d6b1e318c)] ?_
  decide +kernel

theorem step24773 : Forces 17 181 12 [1,3,9,0,10,0,0,8,0,6,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941754931478c41862083102),(4,p 0x2186184d5a8c96941754831478c41862083102),(12,p 0x2186174d5a8c9694154c831478c41852082902),(8,p 0x2185b64c5a8b94941344731458841842082102),(4,p 0x85b6592d6a1494913c63142108),(2,p 0x85b64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step24774 : Forces 17 181 12 [1,3,9,11,10,0,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0baa498a1cc40c61863083182),(4,p 0x10c30c26ad464b4a0baa418a1cc40c61863083182),(12,p 0x430c2e9ab5192d282a99062873103186),(8,p 0x10c2db262d45ca4a09a2398a),(4,p 0x42db2c96b50a4a489e318a),(2,p 0x42db25ad625291e318c)] ?_
  decide +kernel

theorem step24775 : Forces 17 181 12 [1,3,9,0,10,11,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x10c30b66ad464b4a0a94730839468c41862083102),(834,p 0x3edb2b96b5094a439ce),(833,p 0x75b64b5ac39ce)] ?_
  decide +kernel

theorem step24776 : Forces 17 181 12 [1,3,9,0,10,0,11,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(121,p 0x10c30c282d46cc4a0624e5ca31489041882084102),(524,p 0x10c30b66ad464b4a0524e4c831468a41852082902),(303,p 0x10c2eb662d45cb4a0524e44831468a41852082902),(20,p 0x216d964b5a852523c63142108),(121,p 0x216d95cb5a84a523c63142108),(443,p 0x7db64b5ac318c),(41,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step24777 : Forces 17 181 12 [1,3,9,0,10,0,0,8,11,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(130,p 0x10c30ba6ad4356918b41754a31478c41862083102),(259,p 0x10c30ba6ad4356918b41754931468c41862083102),(129,p 0x10c30b66ad4316918b41754931468c41862083102),(173,p 0x10c30b66ad4316916b4154c831468a41852082902),(173,p 0x10c2eb662d42d6916b41544731458a41852082902),(713,p 0x42db25ad63c63182108),(43,p 0x1d6d92d6b1e318c),(345,p 0x6b5a)] ?_
  decide +kernel

theorem step24778 : Forces 17 181 12 [1,3,9,0,10,0,0,8,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10c2e9ac58d628c96941544831468a41852082902),(526,p 0x216cc6304a523c63182108),(1053,p 0x75b318c1e318c)] ?_
  decide +kernel

theorem step24779 : Forces 17 181 12 [1,3,9,0,10,0,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x10c2835884e5a8c98941754831478c41862083102),(303,p 0x10c2835874d5a8c98941754831478c41862083102),(454,p 0x10c283586cd5a8c96941544831468a41852082902),(909,p 0x39ce1e318c)] ?_
  decide +kernel

theorem step24780 : Forces 17 181 12 [1,3,9,0,10,0,0,8,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x10a0e6a16cd5a8c9694154c831468c41852082902),(357,p 0x10a0e6a16cd5a8b9694154c831468a41852082902),(357,p 0x10a0e6a16cd5a8b96941544831468a41852082902),(358,p 0xe7385ad625291e318c),(357,p 0x2d6b1e318c),(357,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24781 : Forces 17 181 12 [1,3,9,0,10,0,0,8,0,6,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step10145 : Forces 17 181 11 [1,3,9,0,10,0,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24774⟩, True.intro⟩, step24775⟩, step24776⟩, True.intro⟩, step24777⟩, True.intro⟩, step24778⟩, step24779⟩, step24780⟩, step24781⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
