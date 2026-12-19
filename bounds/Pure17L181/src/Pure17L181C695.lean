import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25367 : Forces 17 181 12 [1,3,0,10,0,0,0,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32caeaa6394834618830c2),(4,p 0x10a0d621356a32baeaa2394834618830c2),(12,p 0x10a0d61d356a32baa9a2394834518828c2),(8,p 0x109ad619316a2eaa689e294824418820c2),(4,p 0x6b5a64b5a8aa289e314a1c318818c2),(2,p 0x1ad68b5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step25368 : Forces 17 181 12 [1,3,11,10,0,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step25369 : Forces 17 181 12 [1,3,0,10,11,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(110,p 0x8506b0e9ab519657548314418834618830c2),(659,p 0x8506b0e9ab5195d54c8314398834518828c2),(110,p 0x8506b0d9ab5195d54c8314398834518828c2),(110,p 0x7cd6b0c98b51955544731439882c518828c2)] ?_
  decide +kernel

theorem step46816 : Forces 17 181 13 [1,3,0,10,0,11,0,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step46817 : Forces 17 181 13 [1,3,12,10,0,11,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step46818 : Forces 17 181 13 [1,3,0,10,12,11,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(180,p 0x42835884d5a8cb2b94730939439c834618830c2),(60,p 0x42835874d5a8caea92730839439c834618830c2),(585,p 0x42835874d5a8caea92730839439c834518828c2),(60,p 0x42735864c5a8caea92730839439c834518828c2),(15,p 0x1b35ac3262d45d544839839ca2c518828c2),(179,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step67461 : Forces 17 181 14 [1,3,0,10,0,11,12,0,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67462 : Forces 17 181 14 [1,3,13,10,0,11,12,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67463 : Forces 17 181 14 [1,3,0,10,13,11,12,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step103958 : Forces 17 181 16 [1,3,0,10,0,11,12,13,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103959 : Forces 17 181 16 [1,3,15,10,0,11,12,13,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step103960 : Forces 17 181 16 [1,3,0,10,15,11,12,13,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step103961 : Forces 17 181 16 [1,3,0,10,0,11,12,13,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step103962 : Forces 17 181 16 [1,3,0,10,0,11,12,13,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step103963 : Forces 17 181 16 [1,3,0,10,0,11,12,13,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step83022 : Forces 17 181 15 [1,3,0,10,0,11,12,13,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103959⟩, True.intro⟩, step103960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103961⟩, True.intro⟩, step103962⟩, True.intro⟩, step103963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67464 : Forces 17 181 14 [1,3,0,10,0,11,12,13,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83022
  decide +kernel

theorem step67465 : Forces 17 181 14 [1,3,0,10,0,11,12,0,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10007 [(152,p 0x2141ac4282d4356932620e2d062641483c718838c2),(151,p 0x2141ac366ad431692e520e25061e39482c518828c2),(606,p 0x2141ac3662d431692e520e25061e39482c518828c2),(152,p 0xe9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step67466 : Forces 17 181 14 [1,3,0,10,0,11,12,0,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10002 [(510,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(117,p 0x84e6b0baa420e21061a294824418820c2),(98,p 0x3a6b585d321071a294824418820c2),(79,p 0xe9ad61544841c294a24418820c2),(98,p 0x1ad69544841c294a24418820c2)] ?_
  decide +kernel

theorem step67467 : Forces 17 181 14 [1,3,0,10,0,11,12,0,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46819 : Forces 17 181 13 [1,3,0,10,0,11,12,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67462⟩, True.intro⟩, step67463⟩, True.intro⟩, True.intro⟩, step67464⟩, step67465⟩, True.intro⟩, step67466⟩, True.intro⟩, step67467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67468 : Forces 17 181 14 [1,3,0,10,0,11,0,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67469 : Forces 17 181 14 [1,3,13,10,0,11,0,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67470 : Forces 17 181 14 [1,3,0,10,13,11,0,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103964 : Forces 17 181 16 [1,3,0,10,0,11,13,12,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103965 : Forces 17 181 16 [1,3,15,10,0,11,13,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step103966 : Forces 17 181 16 [1,3,0,10,15,11,13,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step103967 : Forces 17 181 16 [1,3,0,10,0,11,13,12,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step103968 : Forces 17 181 16 [1,3,0,10,0,11,13,12,0,6,15,8,0,9,5,2] [] Required := by
  refine priced 10002 [(145,p 0x10a0d6106ac835464c4a0624e2d262641483c718838c2),(435,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(290,p 0x1f35ac2a525025271a294824418820c2),(144,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step103969 : Forces 17 181 16 [1,3,0,10,0,11,13,12,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step83023 : Forces 17 181 15 [1,3,0,10,0,11,13,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103965⟩, True.intro⟩, step103966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103967⟩, True.intro⟩, step103968⟩, True.intro⟩, step103969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67471 : Forces 17 181 14 [1,3,0,10,0,11,13,12,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83023
  decide +kernel

theorem step67472 : Forces 17 181 14 [1,3,0,10,0,11,0,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(676,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(270,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(135,p 0xd6b4c96b5111ce61a294824418820c2)] ?_
  decide +kernel

theorem step67473 : Forces 17 181 14 [1,3,0,10,0,11,0,12,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67474 : Forces 17 181 14 [1,3,0,10,0,11,0,12,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step46820 : Forces 17 181 13 [1,3,0,10,0,11,0,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67469⟩, True.intro⟩, step67470⟩, True.intro⟩, step67471⟩, True.intro⟩, step67472⟩, True.intro⟩, step67473⟩, True.intro⟩, step67474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46821 : Forces 17 181 13 [1,3,0,10,0,11,0,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(55,p 0x4283588505a86ad26592ce62641483c718838c2),(218,p 0x42835874d5a862d265728e622394834618830c2),(72,p 0x4283586cd5a862d25d524e61e394834518828c2),(491,p 0x4283586cd5a862d25d524e61e39482c518828c2),(73,p 0x4283586cc5a862d25d524e61e39482c518828c2),(127,p 0x3a6b5864c5a85ad25511ce61a294824418820c2)] ?_
  decide +kernel

theorem step46822 : Forces 17 181 13 [1,3,0,10,0,11,0,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10002 [(156,p 0x42835841ab20d51d6592ce62641483c718838c2),(157,p 0x42835841ab20d51b6592ce62241483c618830c2),(312,p 0x42835841ab1ad5195d728e622394834618830c2),(156,p 0x1ad6974d11ce61a294824418820c2),(313,p 0x1ad69344739c294a1c318818c2)] ?_
  decide +kernel

theorem step46823 : Forces 17 181 13 [1,3,0,10,0,11,0,0,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step25370 : Forces 17 181 12 [1,3,0,10,0,11,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step46816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46817⟩, True.intro⟩, step46818⟩, True.intro⟩, step46819⟩, step46820⟩, step46821⟩, True.intro⟩, step46822⟩, True.intro⟩, step46823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46824 : Forces 17 181 13 [1,3,0,10,0,0,11,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step46825 : Forces 17 181 13 [1,3,12,10,0,0,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step46826 : Forces 17 181 13 [1,3,0,10,12,0,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(114,p 0x4283588505a8db2620e5ca31441883c718838c2),(418,p 0x42835874d5a8cae520e4c8314398834518828c2),(343,p 0x4283586cc5a8cae520e448314398834518828c2),(76,p 0x426b5864c5a8cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step67475 : Forces 17 181 14 [1,3,0,10,0,12,11,0,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67476 : Forces 17 181 14 [1,3,13,10,0,12,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67477 : Forces 17 181 14 [1,3,0,10,13,12,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step103970 : Forces 17 181 16 [1,3,0,10,0,12,11,13,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103971 : Forces 17 181 16 [1,3,15,10,0,12,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step103972 : Forces 17 181 16 [1,3,0,10,15,12,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103973 : Forces 17 181 16 [1,3,0,10,0,12,11,13,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step103974 : Forces 17 181 16 [1,3,0,10,0,12,11,13,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step103975 : Forces 17 181 16 [1,3,0,10,0,12,11,13,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step83024 : Forces 17 181 15 [1,3,0,10,0,12,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103971⟩, True.intro⟩, step103972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103973⟩, True.intro⟩, step103974⟩, True.intro⟩, step103975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67478 : Forces 17 181 14 [1,3,0,10,0,12,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83024
  decide +kernel

theorem step67479 : Forces 17 181 14 [1,3,0,10,0,12,11,0,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10007 [(152,p 0x2141ac4282d4356932620e2d062641483c718838c2),(151,p 0x2141ac366ad431692e520e25061e39482c518828c2),(606,p 0x2141ac3662d431692e520e25061e39482c518828c2),(152,p 0xe9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step67480 : Forces 17 181 14 [1,3,0,10,0,12,11,0,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10002 [(510,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(117,p 0x84e6b0baa420e21061a294824418820c2),(98,p 0x3a6b585d321071a294824418820c2),(79,p 0xe9ad61544841c294a24418820c2),(98,p 0x1ad69544841c294a24418820c2)] ?_
  decide +kernel

theorem step67481 : Forces 17 181 14 [1,3,0,10,0,12,11,0,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46827 : Forces 17 181 13 [1,3,0,10,0,12,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67476⟩, True.intro⟩, step67477⟩, True.intro⟩, True.intro⟩, step67478⟩, step67479⟩, True.intro⟩, step67480⟩, True.intro⟩, step67481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67482 : Forces 17 181 14 [1,3,0,10,0,0,11,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67483 : Forces 17 181 14 [1,3,13,10,0,0,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67484 : Forces 17 181 14 [1,3,0,10,13,0,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step103976 : Forces 17 181 16 [1,3,0,10,0,13,11,12,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103977 : Forces 17 181 16 [1,3,15,10,0,13,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step103978 : Forces 17 181 16 [1,3,0,10,15,13,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103979 : Forces 17 181 16 [1,3,0,10,0,13,11,12,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step103980 : Forces 17 181 16 [1,3,0,10,0,13,11,12,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step103981 : Forces 17 181 16 [1,3,0,10,0,13,11,12,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step83025 : Forces 17 181 15 [1,3,0,10,0,13,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103977⟩, True.intro⟩, step103978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103979⟩, True.intro⟩, step103980⟩, True.intro⟩, step103981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67485 : Forces 17 181 14 [1,3,0,10,0,13,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83025
  decide +kernel

theorem step67486 : Forces 17 181 14 [1,3,0,10,0,0,11,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step67487 : Forces 17 181 14 [1,3,0,10,0,0,11,12,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step67488 : Forces 17 181 14 [1,3,0,10,0,0,11,12,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step46828 : Forces 17 181 13 [1,3,0,10,0,0,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67483⟩, True.intro⟩, step67484⟩, step67485⟩, True.intro⟩, True.intro⟩, step67486⟩, True.intro⟩, step67487⟩, True.intro⟩, step67488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46829 : Forces 17 181 13 [1,3,0,10,0,0,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(95,p 0x42835884f5a86ad264c41cbaa49483c718838c2),(95,p 0x4283586cd5a862d25ca41caa239482c518828c2),(667,p 0x4283586cd5a862d25ca41c99e39482c518828c2),(95,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(143,p 0x325ad421081e294a1c318818c2),(143,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step46830 : Forces 17 181 13 [1,3,0,10,0,0,11,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10007 [(354,p 0x42835841ab20d51b64c41cba641483c718838c2),(151,p 0x42835841ab1cd51964b41c9a2394834518828c2),(51,p 0x42835839ab1ad5195cb41c99e39482c518828c2),(50,p 0x42835835ab1ad5195cb41c99e39482c518828c2),(51,p 0x42835835ab1ad5195ca41c89e39482c518828c2),(303,p 0x1ad69544841c796294824418820c2)] ?_
  decide +kernel

theorem step46831 : Forces 17 181 13 [1,3,0,10,0,0,11,0,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25371 : Forces 17 181 12 [1,3,0,10,0,0,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step46824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46825⟩, True.intro⟩, step46826⟩, step46827⟩, True.intro⟩, step46828⟩, step46829⟩, True.intro⟩, step46830⟩, True.intro⟩, step46831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46832 : Forces 17 181 13 [1,3,0,10,0,0,0,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step46833 : Forces 17 181 13 [1,3,12,10,0,0,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step46834 : Forces 17 181 13 [1,3,0,10,12,0,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10005 [(312,p 0x42835874d5a8c9894174c8314398834618830c2),(313,p 0x42835874d5a8c9694154c8314398834518828c2),(313,p 0x4283586cd5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step67489 : Forces 17 181 14 [1,3,0,10,0,12,0,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67490 : Forces 17 181 14 [1,3,13,10,0,12,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67491 : Forces 17 181 14 [1,3,0,10,13,12,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103982 : Forces 17 181 16 [1,3,0,10,0,12,13,11,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103983 : Forces 17 181 16 [1,3,15,10,0,12,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step103984 : Forces 17 181 16 [1,3,0,10,15,12,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step103985 : Forces 17 181 16 [1,3,0,10,0,12,13,11,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step103986 : Forces 17 181 16 [1,3,0,10,0,12,13,11,0,6,15,8,0,9,5,2] [] Required := by
  refine priced 10002 [(145,p 0x10a0d6106ac835464c4a0624e2d262641483c718838c2),(435,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(290,p 0x1f35ac2a525025271a294824418820c2),(144,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step103987 : Forces 17 181 16 [1,3,0,10,0,12,13,11,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step83026 : Forces 17 181 15 [1,3,0,10,0,12,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103983⟩, True.intro⟩, step103984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103985⟩, True.intro⟩, step103986⟩, True.intro⟩, step103987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67492 : Forces 17 181 14 [1,3,0,10,0,12,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83026
  decide +kernel

theorem step67493 : Forces 17 181 14 [1,3,0,10,0,12,0,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(676,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(270,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(135,p 0xd6b4c96b5111ce61a294824418820c2)] ?_
  decide +kernel

theorem step67494 : Forces 17 181 14 [1,3,0,10,0,12,0,11,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67495 : Forces 17 181 14 [1,3,0,10,0,12,0,11,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step46835 : Forces 17 181 13 [1,3,0,10,0,12,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67490⟩, True.intro⟩, step67491⟩, True.intro⟩, step67492⟩, True.intro⟩, step67493⟩, True.intro⟩, step67494⟩, True.intro⟩, step67495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67496 : Forces 17 181 14 [1,3,0,10,0,0,12,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67497 : Forces 17 181 14 [1,3,13,10,0,0,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67498 : Forces 17 181 14 [1,3,0,10,13,0,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step103988 : Forces 17 181 16 [1,3,0,10,0,13,12,11,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103989 : Forces 17 181 16 [1,3,15,10,0,13,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step103990 : Forces 17 181 16 [1,3,0,10,15,13,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step103991 : Forces 17 181 16 [1,3,0,10,0,13,12,11,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step103992 : Forces 17 181 16 [1,3,0,10,0,13,12,11,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step103993 : Forces 17 181 16 [1,3,0,10,0,13,12,11,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step83027 : Forces 17 181 15 [1,3,0,10,0,13,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step103988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103989⟩, True.intro⟩, step103990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103991⟩, True.intro⟩, step103992⟩, True.intro⟩, step103993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67499 : Forces 17 181 14 [1,3,0,10,0,13,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83027
  decide +kernel

theorem step67500 : Forces 17 181 14 [1,3,0,10,0,0,12,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step67501 : Forces 17 181 14 [1,3,0,10,0,0,12,11,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step67502 : Forces 17 181 14 [1,3,0,10,0,0,12,11,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step46836 : Forces 17 181 13 [1,3,0,10,0,0,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67497⟩, True.intro⟩, step67498⟩, step67499⟩, True.intro⟩, True.intro⟩, step67500⟩, True.intro⟩, step67501⟩, True.intro⟩, step67502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46837 : Forces 17 181 13 [1,3,0,10,0,0,0,11,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(103,p 0x42835874d5a862d231682aaa2394834618830c2),(309,p 0x42835874d5a862d231682aaa2394834518828c2),(103,p 0x4283586cc5a862d231682aaa2394834518828c2),(413,p 0x4283586cc5a862d231682a99e31482c518828c2),(103,p 0x42835864c5a862d231682a99e31482c518828c2)] ?_
  decide +kernel

theorem step46838 : Forces 17 181 13 [1,3,0,10,0,0,0,11,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 9997 [(123,p 0x42835841ab20d51b312832aa6414834618830c2),(371,p 0x42835841ab20d51b312832aa2414834618830c2),(123,p 0x42835841ab1ad51931282eaa2394834618830c2),(864,p 0x94a479a294a1c318818c2),(494,p 0x1e318c)] ?_
  decide +kernel

theorem step46839 : Forces 17 181 13 [1,3,0,10,0,0,0,11,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25372 : Forces 17 181 12 [1,3,0,10,0,0,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step46832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46833⟩, True.intro⟩, step46834⟩, step46835⟩, step46836⟩, True.intro⟩, step46837⟩, True.intro⟩, step46838⟩, True.intro⟩, step46839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25373 : Forces 17 181 12 [1,3,0,10,0,0,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 714 [(7,p 0x8506b10a0b50e5a4cb2ba641483c718838c2),(3,p 0x8506b109cb50d5a4caeaa2394834618830c2),(4,p 0x8506b0e9ab50c5a4caea9e394834618830c2),(53,p 0x8506b0d98b50c5a4baa99e39482c518828c2),(7,p 0x74d6b0c98b50c5a4aa279a294824418820c2),(1,p 0xd6b4c98b50b5a49a279a294824418820c2)] ?_
  decide +kernel

theorem step25374 : Forces 17 181 12 [1,3,0,10,0,0,0,0,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x8506b0835641aa32cb2aa241483c618830c2),(1,p 0xaa279a294a1c318818c2)] ?_
  decide +kernel

theorem step25375 : Forces 17 181 12 [1,3,0,10,0,0,0,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32caeaa6394834618830c2),(4,p 0x21356a32baeaa2394834618830c2),(12,p 0x1d356a32baa9a2394834518828c2),(8,p 0x19316a2eaa689e294824418820c2),(4,p 0x64b5a8aa289e314a1c318818c2),(2,p 0xb5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step10325 : Forces 17 181 11 [1,3,0,10,0,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step25367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25368⟩, True.intro⟩, step25369⟩, step25370⟩, step25371⟩, step25372⟩, step25373⟩, True.intro⟩, step25374⟩, True.intro⟩, step25375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
