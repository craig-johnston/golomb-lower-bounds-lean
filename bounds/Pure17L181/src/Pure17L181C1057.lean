import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53334 : Forces 17 181 13 [1,3,12,0,0,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step89738 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step89739 : Forces 17 181 15 [1,3,14,12,0,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step89740 : Forces 17 181 15 [1,3,0,12,14,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step112335 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112336 : Forces 17 181 16 [1,3,15,12,0,14,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step112337 : Forces 17 181 16 [1,3,0,12,15,14,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a32a948388418420a2c518828c2),(1,p 0x2d6b264210)] ?_
  decide +kernel

theorem step142073 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142074 : Forces 17 181 17 [1,3,16,12,0,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step142075 : Forces 17 181 17 [1,3,0,12,16,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step142076 : Forces 17 181 17 [1,3,0,12,0,14,9,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142077 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step142078 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112338 : Forces 17 181 16 [1,3,0,12,0,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142074⟩, True.intro⟩, step142075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142076⟩, True.intro⟩, step142077⟩, True.intro⟩, step142078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112339 : Forces 17 181 16 [1,3,0,12,0,14,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112340 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112341 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step89741 : Forces 17 181 15 [1,3,0,12,0,14,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112336⟩, True.intro⟩, step112337⟩, True.intro⟩, True.intro⟩, step112338⟩, step112339⟩, True.intro⟩, step112340⟩, True.intro⟩, step112341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112342 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step112343 : Forces 17 181 16 [1,3,15,12,0,0,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step112344 : Forces 17 181 16 [1,3,0,12,15,0,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step142079 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142080 : Forces 17 181 17 [1,3,16,12,0,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step142081 : Forces 17 181 17 [1,3,0,12,16,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(370,p 0x2141ac3662d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step142082 : Forces 17 181 17 [1,3,0,12,0,15,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142083 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142084 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112345 : Forces 17 181 16 [1,3,0,12,0,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142080⟩, True.intro⟩, step142081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142082⟩, True.intro⟩, step142083⟩, True.intro⟩, step142084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112346 : Forces 17 181 16 [1,3,0,12,0,0,9,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112347 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112348 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step89742 : Forces 17 181 15 [1,3,0,12,0,0,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112343⟩, True.intro⟩, step112344⟩, step112345⟩, True.intro⟩, True.intro⟩, step112346⟩, True.intro⟩, step112347⟩, True.intro⟩, step112348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89743 : Forces 17 181 15 [1,3,0,12,0,0,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step112349 : Forces 17 181 16 [1,3,0,12,0,0,9,0,0,8,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step112350 : Forces 17 181 16 [1,3,15,12,0,0,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step112351 : Forces 17 181 16 [1,3,0,12,15,0,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(159,p 0x10a0d60e6accae520e44731439882c518828c2),(159,p 0x10a0d60e6accaa520e44731439882c518828c2),(159,p 0x10a0d60d6accaa520e44731439882c518828c2),(952,p 0x990840631818c6)] ?_
  decide +kernel

theorem step112352 : Forces 17 181 16 [1,3,0,12,0,15,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step112353 : Forces 17 181 16 [1,3,0,12,0,0,9,15,0,8,14,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step112354 : Forces 17 181 16 [1,3,0,12,0,0,9,0,15,8,14,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b545ca41c99e39482c518828c2),(2,p 0x421034529418c6)] ?_
  decide +kernel

theorem step112355 : Forces 17 181 16 [1,3,0,12,0,0,9,0,0,8,14,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41caa6394834618830c2),(4,p 0x195cb41caa2394834618830c2),(12,p 0x195ca41c9a2394834518828c2),(8,p 0x1754941c89e294824418820c2),(4,p 0x55121071e314a1c318818c2),(2,p 0x1321081a294a1c318818c2)] ?_
  decide +kernel

theorem step89744 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112350⟩, True.intro⟩, step112351⟩, step112352⟩, True.intro⟩, step112353⟩, step112354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89745 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step71596 : Forces 17 181 14 [1,3,0,12,0,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89739⟩, True.intro⟩, step89740⟩, step89741⟩, True.intro⟩, step89742⟩, step89743⟩, True.intro⟩, step89744⟩, True.intro⟩, step89745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53335 : Forces 17 181 13 [1,3,0,12,0,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71596
  decide +kernel

theorem step89746 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step89747 : Forces 17 181 15 [1,3,14,0,12,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step89748 : Forces 17 181 15 [1,3,0,14,12,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step112356 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step112357 : Forces 17 181 16 [1,3,15,0,12,14,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step112358 : Forces 17 181 16 [1,3,0,15,12,14,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a32a948388418420a2c518828c2),(1,p 0x2d6b264210)] ?_
  decide +kernel

theorem step142085 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165239 : Forces 17 181 18 [1,3,16,0,12,14,9,15,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165240 : Forces 17 181 18 [1,3,16,17,12,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d45ca4a0524e),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step174913 : Forces 17 181 19 [1,3,16,0,12,14,9,15,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174914 : Forces 17 181 19 [1,3,16,18,12,14,9,15,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 49 ?_
  decide +kernel

theorem step174915 : Forces 17 181 19 [1,3,16,0,12,14,9,15,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step174916 : Forces 17 181 19 [1,3,16,0,12,14,9,15,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step165241 : Forces 17 181 18 [1,3,16,0,12,14,9,15,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174915⟩, True.intro⟩, step174916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165242 : Forces 17 181 18 [1,3,16,0,12,14,9,15,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step165243 : Forces 17 181 18 [1,3,16,0,12,14,9,15,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142086 : Forces 17 181 17 [1,3,16,0,12,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165241⟩, True.intro⟩, step165242⟩, True.intro⟩, step165243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142087 : Forces 17 181 17 [1,3,0,16,12,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step142088 : Forces 17 181 17 [1,3,0,0,12,14,9,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142089 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step142090 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step112359 : Forces 17 181 16 [1,3,0,0,12,14,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142086⟩, step142087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142088⟩, True.intro⟩, step142089⟩, True.intro⟩, step142090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112360 : Forces 17 181 16 [1,3,0,0,12,14,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112361 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112362 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89749 : Forces 17 181 15 [1,3,0,0,12,14,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112357⟩, step112358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112359⟩, step112360⟩, True.intro⟩, step112361⟩, True.intro⟩, step112362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112363 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112364 : Forces 17 181 16 [1,3,15,0,12,0,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112365 : Forces 17 181 16 [1,3,0,15,12,0,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step142091 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165244 : Forces 17 181 18 [1,3,16,0,12,15,9,14,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165245 : Forces 17 181 18 [1,3,16,17,12,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step174917 : Forces 17 181 19 [1,3,16,0,12,15,9,14,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174918 : Forces 17 181 19 [1,3,16,18,12,15,9,14,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 38 ?_
  decide +kernel

theorem step174919 : Forces 17 181 19 [1,3,16,0,12,15,9,14,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step174920 : Forces 17 181 19 [1,3,16,0,12,15,9,14,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165246 : Forces 17 181 18 [1,3,16,0,12,15,9,14,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174919⟩, True.intro⟩, step174920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165247 : Forces 17 181 18 [1,3,16,0,12,15,9,14,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165248 : Forces 17 181 18 [1,3,16,0,12,15,9,14,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142092 : Forces 17 181 17 [1,3,16,0,12,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165246⟩, True.intro⟩, step165247⟩, True.intro⟩, step165248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142093 : Forces 17 181 17 [1,3,0,16,12,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(370,p 0x2141ac3662d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step142094 : Forces 17 181 17 [1,3,0,0,12,15,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142095 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142096 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112366 : Forces 17 181 16 [1,3,0,0,12,15,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142092⟩, step142093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142094⟩, True.intro⟩, step142095⟩, True.intro⟩, step142096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112367 : Forces 17 181 16 [1,3,0,0,12,0,9,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112368 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112369 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89750 : Forces 17 181 15 [1,3,0,0,12,0,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112364⟩, step112365⟩, True.intro⟩, step112366⟩, True.intro⟩, True.intro⟩, step112367⟩, True.intro⟩, step112368⟩, True.intro⟩, step112369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112370 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step112371 : Forces 17 181 16 [1,3,15,0,12,0,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step112372 : Forces 17 181 16 [1,3,0,15,12,0,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step142097 : Forces 17 181 17 [1,3,0,0,12,15,9,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step165249 : Forces 17 181 18 [1,3,16,0,12,15,9,0,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step165250 : Forces 17 181 18 [1,3,16,17,12,15,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step174921 : Forces 17 181 19 [1,3,16,0,12,15,9,17,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174922 : Forces 17 181 19 [1,3,16,18,12,15,9,17,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a85ad2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step174923 : Forces 17 181 19 [1,3,16,0,12,15,9,17,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step174924 : Forces 17 181 19 [1,3,16,0,12,15,9,17,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165251 : Forces 17 181 18 [1,3,16,0,12,15,9,17,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174923⟩, True.intro⟩, step174924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165252 : Forces 17 181 18 [1,3,16,0,12,15,9,0,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165253 : Forces 17 181 18 [1,3,16,0,12,15,9,0,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step142098 : Forces 17 181 17 [1,3,16,0,12,15,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165251⟩, True.intro⟩, True.intro⟩, step165252⟩, True.intro⟩, step165253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142099 : Forces 17 181 17 [1,3,0,16,12,15,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(370,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step165254 : Forces 17 181 18 [1,3,0,0,12,15,9,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step174925 : Forces 17 181 19 [1,3,17,0,12,15,9,16,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174926 : Forces 17 181 19 [1,3,17,18,12,15,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step174927 : Forces 17 181 19 [1,3,17,0,12,15,9,16,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step174928 : Forces 17 181 19 [1,3,17,0,12,15,9,16,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step165255 : Forces 17 181 18 [1,3,17,0,12,15,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174927⟩, True.intro⟩, step174928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165256 : Forces 17 181 18 [1,3,0,17,12,15,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165257 : Forces 17 181 18 [1,3,0,0,12,15,9,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165258 : Forces 17 181 18 [1,3,0,0,12,15,9,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142100 : Forces 17 181 17 [1,3,0,0,12,15,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165255⟩, step165256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165257⟩, True.intro⟩, step165258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142101 : Forces 17 181 17 [1,3,0,0,12,15,9,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142102 : Forces 17 181 17 [1,3,0,0,12,15,9,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112373 : Forces 17 181 16 [1,3,0,0,12,15,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142098⟩, step142099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142100⟩, True.intro⟩, True.intro⟩, step142101⟩, True.intro⟩, step142102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112374 : Forces 17 181 16 [1,3,0,0,12,0,9,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step142103 : Forces 17 181 17 [1,3,0,0,12,0,9,0,14,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step142104 : Forces 17 181 17 [1,3,16,0,12,0,9,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step142105 : Forces 17 181 17 [1,3,0,16,12,0,9,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x8506b0735635aa2e520e4c831439882c518828c2),(323,p 0x42835835ab2a520e44731431882c518828c2),(1290,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142106 : Forces 17 181 17 [1,3,0,0,12,16,9,0,14,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142107 : Forces 17 181 17 [1,3,0,0,12,0,9,16,14,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142108 : Forces 17 181 17 [1,3,0,0,12,0,9,0,14,8,15,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112375 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142104⟩, step142105⟩, True.intro⟩, step142106⟩, True.intro⟩, step142107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112376 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89751 : Forces 17 181 15 [1,3,0,0,12,0,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112371⟩, step112372⟩, True.intro⟩, step112373⟩, True.intro⟩, step112374⟩, True.intro⟩, True.intro⟩, step112375⟩, True.intro⟩, step112376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112377 : Forces 17 181 16 [1,3,0,0,12,0,9,0,0,8,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step112378 : Forces 17 181 16 [1,3,15,0,12,0,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step112379 : Forces 17 181 16 [1,3,0,15,12,0,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(159,p 0x10a0d60e6accae520e44731439882c518828c2),(159,p 0x10a0d60e6accaa520e44731439882c518828c2),(159,p 0x10a0d60d6accaa520e44731439882c518828c2),(952,p 0x990840631818c6)] ?_
  decide +kernel

theorem step112380 : Forces 17 181 16 [1,3,0,0,12,15,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step112381 : Forces 17 181 16 [1,3,0,0,12,0,9,15,0,8,14,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step142109 : Forces 17 181 17 [1,3,0,0,12,0,9,0,15,8,14,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step142110 : Forces 17 181 17 [1,3,16,0,12,0,9,0,15,8,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step142111 : Forces 17 181 17 [1,3,0,16,12,0,9,0,15,8,14,10,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x8506b0735635aa2e520e4c831439882c518828c2),(323,p 0x42835835ab2a520e44731431882c518828c2),(1290,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142112 : Forces 17 181 17 [1,3,0,0,12,16,9,0,15,8,14,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step142113 : Forces 17 181 17 [1,3,0,0,12,0,9,16,15,8,14,10,0,6,5,2] [] Required := by
  refine priced 9998 [(308,p 0x42835841ab20d50d6a4a92629134618830c2),(307,p 0x2141ac20d58e6a8990628f34518828c2),(462,p 0x35ad0c63091c318818c2),(1846,p 0x18c61218c6)] ?_
  decide +kernel

theorem step142114 : Forces 17 181 17 [1,3,0,0,12,0,9,0,15,8,14,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step112382 : Forces 17 181 16 [1,3,0,0,12,0,9,0,15,8,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142110⟩, step142111⟩, True.intro⟩, step142112⟩, True.intro⟩, step142113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112383 : Forces 17 181 16 [1,3,0,0,12,0,9,0,0,8,14,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41ca92628f34618830c2),(4,p 0x195cb41ca90628f34618830c2),(12,p 0x195ca41c990628f34518828c2),(8,p 0x1754941c88e628b24418820c2),(4,p 0x1544841c78c62891c318818c2),(2,p 0x1321080c63091c318818c2)] ?_
  decide +kernel

theorem step89752 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112378⟩, step112379⟩, True.intro⟩, step112380⟩, True.intro⟩, step112381⟩, step112382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89753 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71597 : Forces 17 181 14 [1,3,0,0,12,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89747⟩, step89748⟩, True.intro⟩, step89749⟩, True.intro⟩, step89750⟩, step89751⟩, True.intro⟩, step89752⟩, True.intro⟩, step89753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53336 : Forces 17 181 13 [1,3,0,0,12,0,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71597
  decide +kernel

end Pure17L181
