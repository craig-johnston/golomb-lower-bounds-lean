import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89762 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step89763 : Forces 17 181 15 [1,3,14,0,0,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step112412 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step112413 : Forces 17 181 16 [1,3,15,14,0,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step112414 : Forces 17 181 16 [1,3,0,14,15,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step142181 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142182 : Forces 17 181 17 [1,3,16,14,0,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step165359 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165360 : Forces 17 181 18 [1,3,17,14,16,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165361 : Forces 17 181 18 [1,3,0,14,16,15,9,12,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step174969 : Forces 17 181 19 [1,3,0,14,16,15,9,12,0,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174970 : Forces 17 181 19 [1,3,18,14,16,15,9,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174971 : Forces 17 181 19 [1,3,0,14,16,15,9,12,18,8,17,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 30 ?_
  decide +kernel

theorem step174972 : Forces 17 181 19 [1,3,0,14,16,15,9,12,0,8,17,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165362 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165363 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142183 : Forces 17 181 17 [1,3,0,14,16,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165361⟩, True.intro⟩, step165362⟩, True.intro⟩, step165363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142184 : Forces 17 181 17 [1,3,0,14,0,15,9,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142185 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142186 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112415 : Forces 17 181 16 [1,3,0,14,0,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142182⟩, True.intro⟩, step142183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142184⟩, True.intro⟩, step142185⟩, True.intro⟩, step142186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112416 : Forces 17 181 16 [1,3,0,14,0,0,9,12,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(666,p 0x84e6b0c98b50b5a489e294824418820c2),(667,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step142187 : Forces 17 181 17 [1,3,0,14,0,0,9,12,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step142188 : Forces 17 181 17 [1,3,16,14,0,0,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step142189 : Forces 17 181 17 [1,3,0,14,16,0,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e4c831439882c518828c2),(1,p 0x12948631818c6),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step142190 : Forces 17 181 17 [1,3,0,14,0,16,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142191 : Forces 17 181 17 [1,3,0,14,0,0,9,12,16,8,15,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac20d58e6a8aa239482c518828c2),(1,p 0x84e6b089e294824418820c2),(5,p 0x34529418c6)] ?_
  decide +kernel

theorem step142192 : Forces 17 181 17 [1,3,0,14,0,0,9,12,0,8,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step112417 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142188⟩, True.intro⟩, step142189⟩, step142190⟩, True.intro⟩, True.intro⟩, step142191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112418 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89764 : Forces 17 181 15 [1,3,0,14,0,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112413⟩, True.intro⟩, step112414⟩, step112415⟩, True.intro⟩, True.intro⟩, step112416⟩, True.intro⟩, step112417⟩, True.intro⟩, step112418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112419 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112420 : Forces 17 181 16 [1,3,15,0,14,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112421 : Forces 17 181 16 [1,3,0,15,14,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step142193 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142194 : Forces 17 181 17 [1,3,16,0,14,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165364 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165365 : Forces 17 181 18 [1,3,17,16,14,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165366 : Forces 17 181 18 [1,3,0,16,14,15,9,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step174973 : Forces 17 181 19 [1,3,0,16,14,15,9,12,0,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174974 : Forces 17 181 19 [1,3,18,16,14,15,9,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step174975 : Forces 17 181 19 [1,3,0,16,14,15,9,12,18,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step174976 : Forces 17 181 19 [1,3,0,16,14,15,9,12,0,8,17,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step165367 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165368 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142195 : Forces 17 181 17 [1,3,0,16,14,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165366⟩, True.intro⟩, step165367⟩, True.intro⟩, step165368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142196 : Forces 17 181 17 [1,3,0,0,14,15,9,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142197 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142198 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112422 : Forces 17 181 16 [1,3,0,0,14,15,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142194⟩, step142195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142196⟩, True.intro⟩, step142197⟩, True.intro⟩, step142198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112423 : Forces 17 181 16 [1,3,0,0,14,0,9,12,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step142199 : Forces 17 181 17 [1,3,0,0,14,0,9,12,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step142200 : Forces 17 181 17 [1,3,16,0,14,0,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e44831468a41852082902),(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step142201 : Forces 17 181 17 [1,3,0,16,14,0,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e4c831439882c518828c2),(1,p 0x12948631818c6),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step142202 : Forces 17 181 17 [1,3,0,0,14,16,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142203 : Forces 17 181 17 [1,3,0,0,14,0,9,12,16,8,15,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6ac990628d2c518828c2),(1,p 0x18c61218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step142204 : Forces 17 181 17 [1,3,0,0,14,0,9,12,0,8,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49ca92628f34618830c2),(4,p 0xc96940b49ca90628f34618830c2),(12,p 0xc96940a49c990628f34518828c2),(8,p 0xb94940949c88e628b24418820c2),(4,p 0xa4a478c62891c318818c2),(2,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step112424 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142200⟩, step142201⟩, True.intro⟩, step142202⟩, True.intro⟩, True.intro⟩, step142203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112425 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89765 : Forces 17 181 15 [1,3,0,0,14,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112420⟩, step112421⟩, True.intro⟩, step112422⟩, True.intro⟩, True.intro⟩, step112423⟩, True.intro⟩, step112424⟩, True.intro⟩, step112425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112426 : Forces 17 181 16 [1,3,0,0,0,14,9,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step112427 : Forces 17 181 16 [1,3,15,0,0,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step142205 : Forces 17 181 17 [1,3,0,15,0,14,9,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142206 : Forces 17 181 17 [1,3,16,15,0,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step165369 : Forces 17 181 18 [1,3,0,15,16,14,9,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165370 : Forces 17 181 18 [1,3,17,15,16,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165371 : Forces 17 181 18 [1,3,0,15,16,14,9,12,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165372 : Forces 17 181 18 [1,3,0,15,16,14,9,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165373 : Forces 17 181 18 [1,3,0,15,16,14,9,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step142207 : Forces 17 181 17 [1,3,0,15,16,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165371⟩, True.intro⟩, step165372⟩, True.intro⟩, step165373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142208 : Forces 17 181 17 [1,3,0,15,0,14,9,12,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 4999 [(96,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(481,p 0x213dac3262d42d691e314824418820c2),(673,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step165374 : Forces 17 181 18 [1,3,0,15,0,14,9,12,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165375 : Forces 17 181 18 [1,3,17,15,0,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step174977 : Forces 17 181 19 [1,3,0,15,17,14,9,12,0,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174978 : Forces 17 181 19 [1,3,18,15,17,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step174979 : Forces 17 181 19 [1,3,0,15,17,14,9,12,18,8,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174980 : Forces 17 181 19 [1,3,0,15,17,14,9,12,0,8,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165376 : Forces 17 181 18 [1,3,0,15,17,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165377 : Forces 17 181 18 [1,3,0,15,0,14,9,12,17,8,16,10,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e294824418820c2)] ?_
  decide +kernel

theorem step165378 : Forces 17 181 18 [1,3,0,15,0,14,9,12,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142209 : Forces 17 181 17 [1,3,0,15,0,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165375⟩, True.intro⟩, step165376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142210 : Forces 17 181 17 [1,3,0,15,0,14,9,12,0,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112428 : Forces 17 181 16 [1,3,0,15,0,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142206⟩, True.intro⟩, step142207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142208⟩, True.intro⟩, step142209⟩, True.intro⟩, step142210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142211 : Forces 17 181 17 [1,3,0,0,15,14,9,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142212 : Forces 17 181 17 [1,3,16,0,15,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165379 : Forces 17 181 18 [1,3,0,16,15,14,9,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165380 : Forces 17 181 18 [1,3,17,16,15,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165381 : Forces 17 181 18 [1,3,0,16,15,14,9,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step165382 : Forces 17 181 18 [1,3,0,16,15,14,9,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165383 : Forces 17 181 18 [1,3,0,16,15,14,9,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142213 : Forces 17 181 17 [1,3,0,16,15,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165381⟩, True.intro⟩, step165382⟩, True.intro⟩, step165383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165384 : Forces 17 181 18 [1,3,0,0,15,14,9,12,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165385 : Forces 17 181 18 [1,3,17,0,15,14,9,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165386 : Forces 17 181 18 [1,3,0,17,15,14,9,12,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165387 : Forces 17 181 18 [1,3,0,0,15,14,9,12,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165388 : Forces 17 181 18 [1,3,0,0,15,14,9,12,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step142214 : Forces 17 181 17 [1,3,0,0,15,14,9,12,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165385⟩, step165386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165387⟩, True.intro⟩, step165388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165389 : Forces 17 181 18 [1,3,0,0,15,14,9,12,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165390 : Forces 17 181 18 [1,3,17,0,15,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step174981 : Forces 17 181 19 [1,3,0,17,15,14,9,12,0,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174982 : Forces 17 181 19 [1,3,18,17,15,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step174983 : Forces 17 181 19 [1,3,0,17,15,14,9,12,18,8,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174984 : Forces 17 181 19 [1,3,0,17,15,14,9,12,0,8,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step165391 : Forces 17 181 18 [1,3,0,17,15,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165392 : Forces 17 181 18 [1,3,0,0,15,14,9,12,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step165393 : Forces 17 181 18 [1,3,0,0,15,14,9,12,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142215 : Forces 17 181 17 [1,3,0,0,15,14,9,12,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165390⟩, step165391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142216 : Forces 17 181 17 [1,3,0,0,15,14,9,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112429 : Forces 17 181 16 [1,3,0,0,15,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142212⟩, step142213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142214⟩, True.intro⟩, step142215⟩, True.intro⟩, step142216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112430 : Forces 17 181 16 [1,3,0,0,0,14,9,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112431 : Forces 17 181 16 [1,3,0,0,0,14,9,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112432 : Forces 17 181 16 [1,3,0,0,0,14,9,12,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89766 : Forces 17 181 15 [1,3,0,0,0,14,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112427⟩, step112428⟩, step112429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112430⟩, True.intro⟩, step112431⟩, True.intro⟩, step112432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89767 : Forces 17 181 15 [1,3,0,0,0,0,9,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b4913cb24418820c2),(1666,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step89768 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x42835839ab1ad5192d2814939344f2c518828c2),(834,p 0x35ad14948f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step89769 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71599 : Forces 17 181 14 [1,3,0,0,0,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89763⟩, step89764⟩, step89765⟩, step89766⟩, True.intro⟩, True.intro⟩, step89767⟩, True.intro⟩, step89768⟩, True.intro⟩, step89769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53338 : Forces 17 181 13 [1,3,0,0,0,0,9,12,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71599
  decide +kernel

theorem step89770 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step89771 : Forces 17 181 15 [1,3,14,0,0,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884206962108)] ?_
  decide +kernel

theorem step89772 : Forces 17 181 15 [1,3,0,14,0,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(247,p 0x4283586cc5a862d25ca41c9a239482c518828c2),(123,p 0x4283586cc5a862d254a41c89e39482c518828c2),(741,p 0x4283586cc5a862d254a41c89e31482c418820c2),(1482,p 0xb5ac421034529418c6),(493,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step112433 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step112434 : Forces 17 181 16 [1,3,15,0,14,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step112435 : Forces 17 181 16 [1,3,0,15,14,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step142217 : Forces 17 181 17 [1,3,0,0,14,15,9,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step142218 : Forces 17 181 17 [1,3,16,0,14,15,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step165394 : Forces 17 181 18 [1,3,0,16,14,15,9,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165395 : Forces 17 181 18 [1,3,17,16,14,15,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step165396 : Forces 17 181 18 [1,3,0,16,14,15,9,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step174985 : Forces 17 181 19 [1,3,0,16,14,15,9,0,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174986 : Forces 17 181 19 [1,3,18,16,14,15,9,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174987 : Forces 17 181 19 [1,3,0,16,14,15,9,18,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174988 : Forces 17 181 19 [1,3,0,16,14,15,9,0,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step165397 : Forces 17 181 18 [1,3,0,16,14,15,9,0,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165398 : Forces 17 181 18 [1,3,0,16,14,15,9,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142219 : Forces 17 181 17 [1,3,0,16,14,15,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165396⟩, True.intro⟩, True.intro⟩, step165397⟩, True.intro⟩, step165398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165399 : Forces 17 181 18 [1,3,0,0,14,15,9,16,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165400 : Forces 17 181 18 [1,3,17,0,14,15,9,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step165401 : Forces 17 181 18 [1,3,0,17,14,15,9,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165402 : Forces 17 181 18 [1,3,0,0,14,15,9,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step165403 : Forces 17 181 18 [1,3,0,0,14,15,9,16,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step142220 : Forces 17 181 17 [1,3,0,0,14,15,9,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165400⟩, step165401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165402⟩, True.intro⟩, step165403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142221 : Forces 17 181 17 [1,3,0,0,14,15,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142222 : Forces 17 181 17 [1,3,0,0,14,15,9,0,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112436 : Forces 17 181 16 [1,3,0,0,14,15,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142218⟩, step142219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142220⟩, True.intro⟩, True.intro⟩, step142221⟩, True.intro⟩, step142222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112437 : Forces 17 181 16 [1,3,0,0,14,0,9,15,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step142223 : Forces 17 181 17 [1,3,0,0,14,0,9,0,12,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step142224 : Forces 17 181 17 [1,3,16,0,14,0,9,0,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step142225 : Forces 17 181 17 [1,3,0,16,14,0,9,0,12,8,15,10,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x8506b0735635aa2e520e4c831439882c518828c2),(323,p 0x42835835ab2a520e44731431882c518828c2),(1290,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142226 : Forces 17 181 17 [1,3,0,0,14,16,9,0,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142227 : Forces 17 181 17 [1,3,0,0,14,0,9,16,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142228 : Forces 17 181 17 [1,3,0,0,14,0,9,0,12,8,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step112438 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142224⟩, step142225⟩, True.intro⟩, step142226⟩, True.intro⟩, step142227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112439 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89773 : Forces 17 181 15 [1,3,0,0,14,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112434⟩, step112435⟩, True.intro⟩, step112436⟩, True.intro⟩, step112437⟩, True.intro⟩, True.intro⟩, step112438⟩, True.intro⟩, step112439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112440 : Forces 17 181 16 [1,3,0,0,0,14,9,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step112441 : Forces 17 181 16 [1,3,15,0,0,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step142229 : Forces 17 181 17 [1,3,0,15,0,14,9,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step142230 : Forces 17 181 17 [1,3,16,15,0,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step165404 : Forces 17 181 18 [1,3,0,15,16,14,9,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165405 : Forces 17 181 18 [1,3,17,15,16,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step165406 : Forces 17 181 18 [1,3,0,15,16,14,9,17,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step174989 : Forces 17 181 19 [1,3,0,15,16,14,9,0,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174990 : Forces 17 181 19 [1,3,18,15,16,14,9,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step174991 : Forces 17 181 19 [1,3,0,15,16,14,9,18,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174992 : Forces 17 181 19 [1,3,0,15,16,14,9,0,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165407 : Forces 17 181 18 [1,3,0,15,16,14,9,0,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165408 : Forces 17 181 18 [1,3,0,15,16,14,9,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step142231 : Forces 17 181 17 [1,3,0,15,16,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165406⟩, True.intro⟩, True.intro⟩, step165407⟩, True.intro⟩, step165408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142232 : Forces 17 181 17 [1,3,0,15,0,14,9,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 4999 [(96,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(481,p 0x213dac3262d42d691e314824418820c2),(673,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step165409 : Forces 17 181 18 [1,3,0,15,0,14,9,0,12,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step165410 : Forces 17 181 18 [1,3,17,15,0,14,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step165411 : Forces 17 181 18 [1,3,0,15,17,14,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step165412 : Forces 17 181 18 [1,3,0,15,0,14,9,17,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165413 : Forces 17 181 18 [1,3,0,15,0,14,9,0,12,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142233 : Forces 17 181 17 [1,3,0,15,0,14,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165410⟩, True.intro⟩, step165411⟩, True.intro⟩, True.intro⟩, step165412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142234 : Forces 17 181 17 [1,3,0,15,0,14,9,0,12,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step112442 : Forces 17 181 16 [1,3,0,15,0,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142230⟩, True.intro⟩, step142231⟩, True.intro⟩, True.intro⟩, step142232⟩, True.intro⟩, True.intro⟩, step142233⟩, True.intro⟩, step142234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142235 : Forces 17 181 17 [1,3,0,0,15,14,9,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step142236 : Forces 17 181 17 [1,3,16,0,15,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step165414 : Forces 17 181 18 [1,3,0,16,15,14,9,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165415 : Forces 17 181 18 [1,3,17,16,15,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step165416 : Forces 17 181 18 [1,3,0,16,15,14,9,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step174993 : Forces 17 181 19 [1,3,0,16,15,14,9,0,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174994 : Forces 17 181 19 [1,3,18,16,15,14,9,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174995 : Forces 17 181 19 [1,3,0,16,15,14,9,18,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174996 : Forces 17 181 19 [1,3,0,16,15,14,9,0,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165417 : Forces 17 181 18 [1,3,0,16,15,14,9,0,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165418 : Forces 17 181 18 [1,3,0,16,15,14,9,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142237 : Forces 17 181 17 [1,3,0,16,15,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165416⟩, True.intro⟩, True.intro⟩, step165417⟩, True.intro⟩, step165418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142238 : Forces 17 181 17 [1,3,0,0,15,14,9,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a18b48d24418820c2),(2,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step165419 : Forces 17 181 18 [1,3,0,0,15,14,9,0,12,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step165420 : Forces 17 181 18 [1,3,17,0,15,14,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step165421 : Forces 17 181 18 [1,3,0,17,15,14,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step165422 : Forces 17 181 18 [1,3,0,0,15,14,9,17,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165423 : Forces 17 181 18 [1,3,0,0,15,14,9,0,12,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step142239 : Forces 17 181 17 [1,3,0,0,15,14,9,0,12,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165420⟩, step165421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142240 : Forces 17 181 17 [1,3,0,0,15,14,9,0,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112443 : Forces 17 181 16 [1,3,0,0,15,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142236⟩, step142237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142238⟩, True.intro⟩, True.intro⟩, step142239⟩, True.intro⟩, step142240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112444 : Forces 17 181 16 [1,3,0,0,0,14,9,15,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x427b5864c5a862d23cd24418820c2),(1428,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step112445 : Forces 17 181 16 [1,3,0,0,0,14,9,0,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112446 : Forces 17 181 16 [1,3,0,0,0,14,9,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89774 : Forces 17 181 15 [1,3,0,0,0,14,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112441⟩, step112442⟩, step112443⟩, True.intro⟩, True.intro⟩, step112444⟩, True.intro⟩, True.intro⟩, step112445⟩, True.intro⟩, step112446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89775 : Forces 17 181 15 [1,3,0,0,0,0,9,14,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b4913cb24418820c2),(1666,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step89776 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,8,14,10,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a8c96839544f34518828c2),(968,p 0x35ad10840d2c91c318818c2),(645,p 0x21081a59218c6),(1290,p 0x6962108)] ?_
  decide +kernel

theorem step89777 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,8,0,10,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71600 : Forces 17 181 14 [1,3,0,0,0,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89771⟩, step89772⟩, step89773⟩, step89774⟩, True.intro⟩, step89775⟩, True.intro⟩, True.intro⟩, step89776⟩, True.intro⟩, step89777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53339 : Forces 17 181 13 [1,3,0,0,0,0,9,0,12,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71600
  decide +kernel

theorem step53340 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,8,12,10,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53341 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,8,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11952 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,8,0,0,10,6,5,2] [] Required := by
  refine priced 10005 [(65,p 0x861416a36b9683975533c618830c2),(645,p 0x85d356a32b94839344f34518828c2),(322,p 0x6d9316a2ea9283913cb24418820c2),(65,p 0x6d92d6a2a890838f3491c318818c2),(129,p 0x6592d6a2a890838f3491c318818c2),(64,p 0x6572d6a2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step11953 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,8,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a3262505d54cf34618830c2),(4,p 0x21861356a325a505d544f34618830c2),(12,p 0x2185d356a325a5055344f34518828c2),(8,p 0x216d9316a2e52504d13cb24418820c2),(4,p 0x6d964b5a8525244f3491c318818c2),(2,p 0x1b64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11954 : Forces 17 181 11 [1,3,10,0,0,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step53342 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282eaa6394834618830c2),(4,p 0x10c309ab5192d282eaa2394834618830c2),(12,p 0x10c2e9ab5192d282a9a2394834518828c2),(8,p 0x10b6c98b51729282689e294824418820c2),(4,p 0xdb2c96b50a4a489e314a1c318818c2),(2,p 0x36c96b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step53343 : Forces 17 181 13 [1,3,12,10,0,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x86184e5a8d98941755320a41051872883942),(114,p 0x86184d5a8d9894175531ca40e51872883942),(18,p 0x86184d5a8c9894175531ca40e51872883942),(246,p 0x86174d5a8c96941555118a40c51862883142),(13,p 0x86174d5a8c9694154d118a40c51852882942),(42,p 0x85d6cc5a8b96941344f18a40a51852882942),(464,p 0x2175b316a2e52504d13c52902946),(41,p 0x216db316a2e52504d13c52902946),(5,p 0x1d6d9316a2a4a5044f3452902946),(36,p 0x1b6d9316a2a4a5044f3452902946),(5,p 0x1b6d92d6a2a4a5044f3452902946),(39,p 0x1b6592d6a2a4a5044f3452902946),(4,p 0x36cb25ad45494a089e314a),(41,p 0x36cb25ad45494a089e294a),(91,p 0xdb2c96b5094a489a294a),(5,p 0x36c98b5894a489a294a),(986,p 0x36c96b5894a479a294a),(135,p 0x325ad625291e318c)] ?_
  decide +kernel

theorem step53344 : Forces 17 181 13 [1,3,0,10,12,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x86184e5a8c989417549314418834618830c2),(2,p 0x86174d5a8c9694154c8314398834518828c2),(1,p 0x8616cc5a8c9694154c831439882c518828c2),(1,p 0x85b64c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step53345 : Forces 17 181 13 [1,3,0,10,0,12,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(290,p 0x86184e5a8c98941728e622414834618830c2),(145,p 0x8617cd5a8c96941528e622414834618830c2),(579,p 0x85d64c5a8b94941320e61e314824418820c2),(145,p 0x85b64c5a8b94941120e61a314824418820c2),(435,p 0x325ad625290e738529418c6)] ?_
  decide +kernel

theorem step53346 : Forces 17 181 13 [1,3,0,10,0,0,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x86174c5a8c96940a49c9a239482c518828c2),(454,p 0x85d64c5a8b94940949c89e31482c418820c2),(455,p 0x85d64c5a8b94940949c89e314824418820c2),(454,p 0x192d6b1a294a),(455,p 0x325ad6),(454,p 0x5ad6)] ?_
  decide +kernel

theorem step53347 : Forces 17 181 13 [1,3,0,10,0,0,0,9,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x86184e5a862d231682eaa6414834618830c2),(371,p 0x86164c5a862d22d682a99e31482c518828c2),(370,p 0x42db262d42d692689a314824418820c2)] ?_
  decide +kernel

theorem step53348 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x861418b1cc51931282eaa2414834618830c2),(159,p 0x85d318b18c5172d282a89e31482c518828c2),(159,p 0x85b318b18c51729282689a314824418820c2),(317,p 0x85b318b18c51729282289a314824418820c2),(159,p 0x18c60739c294a),(476,p 0x39ce)] ?_
  decide +kernel

theorem step53349 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(275,p 0x8506b109cb51931282eaa2414834618830c2),(92,p 0x8506b0d98b5192d282a9a239482c518828c2),(183,p 0x8506b0c98b5172d282a89e31482c518828c2),(184,p 0x84e6b0c98b51729282689e31482c418820c2),(459,p 0x84e6b0c98b51729282689a314824418820c2),(183,p 0x2d6b12948f34529418c6),(642,p 0xb5ac79a294a)] ?_
  decide +kernel

theorem step53350 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10002 [(756,p 0x42e9ab5192d282a9a2394834518828c2),(58,p 0x42d98b51729282689e314824418820c2),(174,p 0x36c98b51729282689e314824418820c2),(175,p 0x36c96b51729282279a294824418820c2),(523,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step28806 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53343⟩, True.intro⟩, step53344⟩, step53345⟩, step53346⟩, True.intro⟩, step53347⟩, True.intro⟩, step53348⟩, step53349⟩, step53350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11955 : Forces 17 181 11 [1,3,0,10,0,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28806
  decide +kernel

end Pure17L181
