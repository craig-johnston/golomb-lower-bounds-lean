import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90106 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90107 : Forces 17 181 15 [1,3,14,0,0,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step113147 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step113148 : Forces 17 181 16 [1,3,15,14,0,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step113149 : Forces 17 181 16 [1,3,0,14,15,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step143321 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143322 : Forces 17 181 17 [1,3,16,14,0,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166204 : Forces 17 181 18 [1,3,0,14,16,15,10,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166205 : Forces 17 181 18 [1,3,17,14,16,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 31 ?_
  decide +kernel

theorem step166206 : Forces 17 181 18 [1,3,0,14,16,15,10,12,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step166207 : Forces 17 181 18 [1,3,0,14,16,15,10,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166208 : Forces 17 181 18 [1,3,0,14,16,15,10,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143323 : Forces 17 181 17 [1,3,0,14,16,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166206⟩, True.intro⟩, step166207⟩, True.intro⟩, step166208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143324 : Forces 17 181 17 [1,3,0,14,0,15,10,12,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step143325 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143326 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step113150 : Forces 17 181 16 [1,3,0,14,0,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143322⟩, True.intro⟩, step143323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143324⟩, True.intro⟩, step143325⟩, True.intro⟩, step143326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113151 : Forces 17 181 16 [1,3,0,14,0,0,10,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(580,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(145,p 0x10a0d61b316a18b48b5a089e31482c518828c2),(289,p 0x10a0d619316a18b48b5a089e31482c518828c2),(145,p 0x8506b0c98b50c5a489e314824418820c2),(1305,p 0xb5ac318c)] ?_
  decide +kernel

theorem step143327 : Forces 17 181 17 [1,3,0,14,0,0,10,12,0,8,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step143328 : Forces 17 181 17 [1,3,16,14,0,0,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a25291a294a)] ?_
  decide +kernel

theorem step143329 : Forces 17 181 17 [1,3,0,14,16,0,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e4c831439882c518828c2),(1,p 0x12948631818c6),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step166209 : Forces 17 181 18 [1,3,0,14,0,16,10,12,0,8,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step175457 : Forces 17 181 19 [1,3,17,14,0,16,10,12,0,8,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step175458 : Forces 17 181 19 [1,3,17,14,18,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step175459 : Forces 17 181 19 [1,3,17,14,0,16,10,12,18,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175460 : Forces 17 181 19 [1,3,17,14,0,16,10,12,0,8,15,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step166210 : Forces 17 181 18 [1,3,17,14,0,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166211 : Forces 17 181 18 [1,3,0,14,17,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1cd58d6a8c96940a49c4a4c2c518828c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step166212 : Forces 17 181 18 [1,3,0,14,0,16,10,12,17,8,15,9,0,6,5,2] [] Required := by
  refine priced 9999 [(625,p 0x8506b0835639aa2239482c518828c2),(208,p 0x2139ac1a294824418820c2),(3125,p 0x529418c6)] ?_
  decide +kernel

theorem step166213 : Forces 17 181 18 [1,3,0,14,0,16,10,12,0,8,15,9,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step143330 : Forces 17 181 17 [1,3,0,14,0,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166210⟩, True.intro⟩, step166211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143331 : Forces 17 181 17 [1,3,0,14,0,0,10,12,16,8,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step143332 : Forces 17 181 17 [1,3,0,14,0,0,10,12,0,8,15,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step113152 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143328⟩, True.intro⟩, step143329⟩, step143330⟩, True.intro⟩, True.intro⟩, step143331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113153 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step90108 : Forces 17 181 15 [1,3,0,14,0,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113148⟩, True.intro⟩, step113149⟩, step113150⟩, True.intro⟩, True.intro⟩, step113151⟩, True.intro⟩, step113152⟩, True.intro⟩, step113153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113154 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step113155 : Forces 17 181 16 [1,3,15,0,14,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step113156 : Forces 17 181 16 [1,3,0,15,14,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step143333 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143334 : Forces 17 181 17 [1,3,16,0,14,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0x42835864c5a8b94940949c58841842082102),(6,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166214 : Forces 17 181 18 [1,3,0,16,14,15,10,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166215 : Forces 17 181 18 [1,3,17,16,14,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166216 : Forces 17 181 18 [1,3,0,16,14,15,10,12,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step166217 : Forces 17 181 18 [1,3,0,16,14,15,10,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166218 : Forces 17 181 18 [1,3,0,16,14,15,10,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143335 : Forces 17 181 17 [1,3,0,16,14,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166216⟩, True.intro⟩, step166217⟩, True.intro⟩, step166218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166219 : Forces 17 181 18 [1,3,0,0,14,15,10,12,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step166220 : Forces 17 181 18 [1,3,17,0,14,15,10,12,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step166221 : Forces 17 181 18 [1,3,0,17,14,15,10,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 10 46 ?_
  decide +kernel

theorem step166222 : Forces 17 181 18 [1,3,0,0,14,15,10,12,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166223 : Forces 17 181 18 [1,3,0,0,14,15,10,12,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143336 : Forces 17 181 17 [1,3,0,0,14,15,10,12,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166220⟩, step166221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166222⟩, True.intro⟩, step166223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143337 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143338 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113157 : Forces 17 181 16 [1,3,0,0,14,15,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143334⟩, step143335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143336⟩, True.intro⟩, step143337⟩, True.intro⟩, step143338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113158 : Forces 17 181 16 [1,3,0,0,14,0,10,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10006 [(93,p 0x2141ac4272d4316918b40b59ca90628f2c518828c2),(185,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(555,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(186,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(833,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step143339 : Forces 17 181 17 [1,3,0,0,14,0,10,12,0,8,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step143340 : Forces 17 181 17 [1,3,16,0,14,0,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e44831468a41852082902),(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step143341 : Forces 17 181 17 [1,3,0,16,14,0,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e4c831439882c518828c2),(1,p 0x12948631818c6),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step166224 : Forces 17 181 18 [1,3,0,0,14,16,10,12,0,8,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step175461 : Forces 17 181 19 [1,3,17,0,14,16,10,12,0,8,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step175462 : Forces 17 181 19 [1,3,17,18,14,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step175463 : Forces 17 181 19 [1,3,17,0,14,16,10,12,18,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175464 : Forces 17 181 19 [1,3,17,0,14,16,10,12,0,8,15,9,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step166225 : Forces 17 181 18 [1,3,17,0,14,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166226 : Forces 17 181 18 [1,3,0,17,14,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1cd58d6a8c96940a49c4a4c2c518828c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step166227 : Forces 17 181 18 [1,3,0,0,14,16,10,12,17,8,15,9,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 40 ?_
  decide +kernel

theorem step166228 : Forces 17 181 18 [1,3,0,0,14,16,10,12,0,8,15,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step143342 : Forces 17 181 17 [1,3,0,0,14,16,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166225⟩, step166226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143343 : Forces 17 181 17 [1,3,0,0,14,0,10,12,16,8,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step143344 : Forces 17 181 17 [1,3,0,0,14,0,10,12,0,8,15,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step113159 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143340⟩, step143341⟩, True.intro⟩, step143342⟩, True.intro⟩, True.intro⟩, step143343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113160 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step90109 : Forces 17 181 15 [1,3,0,0,14,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113155⟩, step113156⟩, True.intro⟩, step113157⟩, True.intro⟩, True.intro⟩, step113158⟩, True.intro⟩, step113159⟩, True.intro⟩, step113160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113161 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step113162 : Forces 17 181 16 [1,3,15,0,0,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step143345 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143346 : Forces 17 181 17 [1,3,16,15,0,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166229 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166230 : Forces 17 181 18 [1,3,17,15,16,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step166231 : Forces 17 181 18 [1,3,0,15,16,14,10,12,17,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step175465 : Forces 17 181 19 [1,3,0,15,16,14,10,12,0,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175466 : Forces 17 181 19 [1,3,18,15,16,14,10,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step175467 : Forces 17 181 19 [1,3,0,15,16,14,10,12,18,8,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175468 : Forces 17 181 19 [1,3,0,15,16,14,10,12,0,8,17,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166232 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166233 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step143347 : Forces 17 181 17 [1,3,0,15,16,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166231⟩, True.intro⟩, step166232⟩, True.intro⟩, step166233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143348 : Forces 17 181 17 [1,3,0,15,0,14,10,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143349 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143350 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step113163 : Forces 17 181 16 [1,3,0,15,0,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143346⟩, True.intro⟩, step143347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143348⟩, True.intro⟩, step143349⟩, True.intro⟩, step143350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143351 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143352 : Forces 17 181 17 [1,3,16,0,15,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0x42835864c5a8b94940949c58841842082102),(6,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166234 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166235 : Forces 17 181 18 [1,3,17,16,15,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step166236 : Forces 17 181 18 [1,3,0,16,15,14,10,12,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step175469 : Forces 17 181 19 [1,3,0,16,15,14,10,12,0,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175470 : Forces 17 181 19 [1,3,18,16,15,14,10,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step175471 : Forces 17 181 19 [1,3,0,16,15,14,10,12,18,8,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175472 : Forces 17 181 19 [1,3,0,16,15,14,10,12,0,8,17,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166237 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166238 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 39 ?_
  decide +kernel

theorem step143353 : Forces 17 181 17 [1,3,0,16,15,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166236⟩, True.intro⟩, step166237⟩, True.intro⟩, step166238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143354 : Forces 17 181 17 [1,3,0,0,15,14,10,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143355 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143356 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113164 : Forces 17 181 16 [1,3,0,0,15,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143352⟩, step143353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143354⟩, True.intro⟩, step143355⟩, True.intro⟩, step143356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113165 : Forces 17 181 16 [1,3,0,0,0,14,10,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step113166 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113167 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step90110 : Forces 17 181 15 [1,3,0,0,0,14,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113162⟩, step113163⟩, step113164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113165⟩, True.intro⟩, step113166⟩, True.intro⟩, step113167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90111 : Forces 17 181 15 [1,3,0,0,0,0,10,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step90112 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,8,14,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step90113 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71642 : Forces 17 181 14 [1,3,0,0,0,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90107⟩, step90108⟩, step90109⟩, step90110⟩, True.intro⟩, True.intro⟩, step90111⟩, True.intro⟩, step90112⟩, True.intro⟩, step90113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53473 : Forces 17 181 13 [1,3,0,0,0,0,10,12,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71642
  decide +kernel

theorem step90114 : Forces 17 181 15 [1,3,0,0,0,0,10,0,12,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step90115 : Forces 17 181 15 [1,3,14,0,0,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884206962108)] ?_
  decide +kernel

theorem step90116 : Forces 17 181 15 [1,3,0,14,0,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(247,p 0x4283586cc5a862d25ca41c9a239482c518828c2),(123,p 0x4283586cc5a862d254a41c89e39482c518828c2),(741,p 0x4283586cc5a862d254a41c89e31482c418820c2),(1482,p 0xb5ac421034529418c6),(493,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step113168 : Forces 17 181 16 [1,3,0,0,14,0,10,0,12,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step113169 : Forces 17 181 16 [1,3,15,0,14,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step113170 : Forces 17 181 16 [1,3,0,15,14,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x2141ac3a6ad431692e520e4c831439882c518828c2),(323,p 0x2141ac3662d431692a520e44731439882c518828c2),(1290,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step143357 : Forces 17 181 17 [1,3,0,0,14,15,10,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143358 : Forces 17 181 17 [1,3,16,0,14,15,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step143359 : Forces 17 181 17 [1,3,0,16,14,15,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 4999 [(345,p 0x8506b0e98b50c5a4b948389418420a2c518828c2),(172,p 0x4283586cc5a862d254a41c420c2c518828c2),(345,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step143360 : Forces 17 181 17 [1,3,0,0,14,15,10,16,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a18b48d24418820c2),(2,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step143361 : Forces 17 181 17 [1,3,0,0,14,15,10,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143362 : Forces 17 181 17 [1,3,0,0,14,15,10,0,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113171 : Forces 17 181 16 [1,3,0,0,14,15,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143358⟩, step143359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143360⟩, True.intro⟩, True.intro⟩, step143361⟩, True.intro⟩, step143362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113172 : Forces 17 181 16 [1,3,0,0,14,0,10,15,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 10006 [(93,p 0x2141ac4272d4316918b40b59ca90628f2c518828c2),(185,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(555,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(186,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(833,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step113173 : Forces 17 181 16 [1,3,0,0,14,0,10,0,12,8,15,9,0,6,5,2] [] Required := by
  refine priced 10005 [(455,p 0x2141ac20d5906a86b5264b41ca92628f34618830c2),(227,p 0x8506b06b5654a41c88e628d2c518828c2),(227,p 0x6b5a21080c63091c318818c2),(1818,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step113174 : Forces 17 181 16 [1,3,0,0,14,0,10,0,12,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step90117 : Forces 17 181 15 [1,3,0,0,14,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113169⟩, step113170⟩, True.intro⟩, step113171⟩, True.intro⟩, step113172⟩, True.intro⟩, True.intro⟩, step113173⟩, True.intro⟩, step113174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113175 : Forces 17 181 16 [1,3,0,0,0,14,10,0,12,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step113176 : Forces 17 181 16 [1,3,15,0,0,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step113177 : Forces 17 181 16 [1,3,0,15,0,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431692a520e21061e31482c418820c2),(1,p 0x2d6b10840529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step143363 : Forces 17 181 17 [1,3,0,0,15,14,10,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143364 : Forces 17 181 17 [1,3,16,0,15,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166239 : Forces 17 181 18 [1,3,0,16,15,14,10,0,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166240 : Forces 17 181 18 [1,3,17,16,15,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166241 : Forces 17 181 18 [1,3,0,16,15,14,10,17,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step175473 : Forces 17 181 19 [1,3,0,16,15,14,10,0,12,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175474 : Forces 17 181 19 [1,3,18,16,15,14,10,0,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step175475 : Forces 17 181 19 [1,3,0,16,15,14,10,18,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 55 ?_
  decide +kernel

theorem step175476 : Forces 17 181 19 [1,3,0,16,15,14,10,0,12,8,17,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166242 : Forces 17 181 18 [1,3,0,16,15,14,10,0,12,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166243 : Forces 17 181 18 [1,3,0,16,15,14,10,0,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 39 ?_
  decide +kernel

theorem step143365 : Forces 17 181 17 [1,3,0,16,15,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166241⟩, True.intro⟩, True.intro⟩, step166242⟩, True.intro⟩, step166243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143366 : Forces 17 181 17 [1,3,0,0,15,14,10,16,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a18b48d24418820c2),(2,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step143367 : Forces 17 181 17 [1,3,0,0,15,14,10,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143368 : Forces 17 181 17 [1,3,0,0,15,14,10,0,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113178 : Forces 17 181 16 [1,3,0,0,15,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143364⟩, step143365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143366⟩, True.intro⟩, True.intro⟩, step143367⟩, True.intro⟩, step143368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113179 : Forces 17 181 16 [1,3,0,0,0,14,10,15,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x427b5864c5a862d23cd24418820c2),(1428,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step113180 : Forces 17 181 16 [1,3,0,0,0,14,10,0,12,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113181 : Forces 17 181 16 [1,3,0,0,0,14,10,0,12,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step90118 : Forces 17 181 15 [1,3,0,0,0,14,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113176⟩, step113177⟩, step113178⟩, True.intro⟩, True.intro⟩, step113179⟩, True.intro⟩, True.intro⟩, step113180⟩, True.intro⟩, step113181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90119 : Forces 17 181 15 [1,3,0,0,0,0,10,14,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b4913cb24418820c2),(1666,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step90120 : Forces 17 181 15 [1,3,0,0,0,0,10,0,12,8,14,9,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a8c96839544f34518828c2),(968,p 0x35ad10840d2c91c318818c2),(645,p 0x21081a59218c6),(1290,p 0x6962108)] ?_
  decide +kernel

theorem step90121 : Forces 17 181 15 [1,3,0,0,0,0,10,0,12,8,0,9,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71643 : Forces 17 181 14 [1,3,0,0,0,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90115⟩, step90116⟩, step90117⟩, step90118⟩, True.intro⟩, step90119⟩, True.intro⟩, True.intro⟩, step90120⟩, True.intro⟩, step90121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53474 : Forces 17 181 13 [1,3,0,0,0,0,10,0,12,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71643
  decide +kernel

theorem step53475 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,8,12,9,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53476 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,8,0,9,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step53477 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,8,0,9,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step53478 : Forces 17 181 13 [1,3,12,0,0,0,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291e6962108)] ?_
  decide +kernel

theorem step53479 : Forces 17 181 13 [1,3,0,12,0,0,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x8506b109cb51931282eaa2414834618830c2),(322,p 0x8506b0d98b5192d282a89e31482c518828c2),(323,p 0x8506b0c98b51729282689e31482c418820c2),(967,p 0x2d6b12948f34529418c6),(646,p 0x1e318c)] ?_
  decide +kernel

theorem step90122 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step90123 : Forces 17 181 15 [1,3,14,0,12,0,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a523c63182108)] ?_
  decide +kernel

theorem step90124 : Forces 17 181 15 [1,3,0,14,12,0,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9996 [(312,p 0x42835884e5a8c989417548314418834618830c2),(625,p 0x4283586cc5a8c96941544831431882c518828c2),(157,p 0x5ad625291e318c1c318818c2),(156,p 0xb5ac4a523c631818c6)] ?_
  decide +kernel

theorem step113182 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step113183 : Forces 17 181 16 [1,3,15,0,12,14,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step113184 : Forces 17 181 16 [1,3,0,15,12,14,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9996 [(312,p 0x2141ac4272d464c4a0b94730839441c834618830c2),(625,p 0x10a0d61b316a325a5054839841ca2c518828c2),(157,p 0x16b5894a439ce1c318818c2),(156,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step143369 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143370 : Forces 17 181 17 [1,3,16,0,12,14,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c96940a49c68a41852082902),(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step143371 : Forces 17 181 17 [1,3,0,16,12,14,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x8506b109cb519312816938a4984a4a34618830c2),(732,p 0x2141ac3662d464b4a0524e2c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step143372 : Forces 17 181 17 [1,3,0,0,12,14,15,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143373 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143374 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step113185 : Forces 17 181 16 [1,3,0,0,12,14,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143370⟩, step143371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143372⟩, True.intro⟩, step143373⟩, True.intro⟩, step143374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113186 : Forces 17 181 16 [1,3,0,0,12,14,0,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x2141ac4272d4316918b41728e612728f34618830c2),(732,p 0x2141ac3662d4316916b41520e610728d2c518828c2),(244,p 0x5ad61ce71218c6),(243,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step113187 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x2141ac20d5906a8c98941728e612729134618830c2),(455,p 0x2141ac20d58e6a8c98941728e610729134618830c2),(454,p 0x25290e73891c318818c2),(455,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step113188 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90125 : Forces 17 181 15 [1,3,0,0,12,14,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113183⟩, step113184⟩, True.intro⟩, True.intro⟩, step113185⟩, True.intro⟩, step113186⟩, True.intro⟩, step113187⟩, True.intro⟩, step113188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90126 : Forces 17 181 15 [1,3,0,0,12,0,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(233,p 0x4283588505a8c98940b49ca92629134618830c2),(697,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(233,p 0x5ad625290c63091c318818c2),(232,p 0xb5ac4a5218c61218c6)] ?_
  decide +kernel

theorem step90127 : Forces 17 181 15 [1,3,0,0,12,0,0,10,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x42835884e5a862d231682ea92628f34618830c2),(615,p 0x4283586cc5a862d22d682a990628d2c518828c2),(154,p 0x6b5a2d6b1e68c62891c318818c2),(308,p 0x16b58f18c61218c6)] ?_
  decide +kernel

theorem step90128 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,8,14,9,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step90129 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step71644 : Forces 17 181 14 [1,3,0,0,12,0,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90123⟩, step90124⟩, True.intro⟩, step90125⟩, step90126⟩, True.intro⟩, step90127⟩, True.intro⟩, step90128⟩, True.intro⟩, step90129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53480 : Forces 17 181 13 [1,3,0,0,12,0,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71644
  decide +kernel

end Pure17L181
