import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88346 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88347 : Forces 17 181 15 [1,3,14,0,0,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step109409 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step109410 : Forces 17 181 16 [1,3,15,14,0,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step109411 : Forces 17 181 16 [1,3,0,14,15,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step138089 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138090 : Forces 17 181 17 [1,3,16,14,0,15,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step138091 : Forces 17 181 17 [1,3,0,14,16,15,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(370,p 0x2141ac3662d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step138092 : Forces 17 181 17 [1,3,0,14,0,15,8,12,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835874c5a862d22d682239482c518828c2),(588,p 0x213dac3262d42d691e314824418820c2),(1177,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step138093 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138094 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step109412 : Forces 17 181 16 [1,3,0,14,0,15,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138090⟩, True.intro⟩, step138091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138092⟩, True.intro⟩, step138093⟩, True.intro⟩, step138094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109413 : Forces 17 181 16 [1,3,0,14,0,0,8,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(805,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(115,p 0x8506b0d98b50b5a489e314824418820c2),(344,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step138095 : Forces 17 181 17 [1,3,0,14,0,0,8,12,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step138096 : Forces 17 181 17 [1,3,16,14,0,0,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step138097 : Forces 17 181 17 [1,3,0,14,16,0,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x10a0d6106ac735464b4a0524e4c831439882c518828c2),(833,p 0x8506b0735664b4a0524e4c831439882c518828c2),(477,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step138098 : Forces 17 181 17 [1,3,0,14,0,16,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138099 : Forces 17 181 17 [1,3,0,14,0,0,8,12,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138100 : Forces 17 181 17 [1,3,0,14,0,0,8,12,0,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step109414 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138096⟩, True.intro⟩, step138097⟩, step138098⟩, True.intro⟩, True.intro⟩, step138099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109415 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step88348 : Forces 17 181 15 [1,3,0,14,0,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109410⟩, True.intro⟩, step109411⟩, step109412⟩, True.intro⟩, True.intro⟩, step109413⟩, True.intro⟩, step109414⟩, True.intro⟩, step109415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109416 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step109417 : Forces 17 181 16 [1,3,15,0,14,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step109418 : Forces 17 181 16 [1,3,0,15,14,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step138101 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138102 : Forces 17 181 17 [1,3,16,0,14,15,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step138103 : Forces 17 181 17 [1,3,0,16,14,15,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(370,p 0x2141ac3662d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step138104 : Forces 17 181 17 [1,3,0,0,14,15,8,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step138105 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138106 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109419 : Forces 17 181 16 [1,3,0,0,14,15,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138102⟩, step138103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138104⟩, True.intro⟩, step138105⟩, True.intro⟩, step138106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109420 : Forces 17 181 16 [1,3,0,0,14,0,8,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step138107 : Forces 17 181 17 [1,3,0,0,14,0,8,12,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step138108 : Forces 17 181 17 [1,3,16,0,14,0,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step138109 : Forces 17 181 17 [1,3,0,16,14,0,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x10a0d6106ac735464b4a0524e4c831439882c518828c2),(833,p 0x8506b0735664b4a0524e4c831439882c518828c2),(477,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step138110 : Forces 17 181 17 [1,3,0,0,14,16,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138111 : Forces 17 181 17 [1,3,0,0,14,0,8,12,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138112 : Forces 17 181 17 [1,3,0,0,14,0,8,12,0,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49ca92628f34618830c2),(4,p 0xc96940b49ca90628f34618830c2),(12,p 0xc96940a49c990628f34518828c2),(8,p 0xb94940949c88e628b24418820c2),(4,p 0xa4a478c62891c318818c2),(2,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step109421 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138108⟩, step138109⟩, True.intro⟩, step138110⟩, True.intro⟩, True.intro⟩, step138111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109422 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step88349 : Forces 17 181 15 [1,3,0,0,14,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109417⟩, step109418⟩, True.intro⟩, step109419⟩, True.intro⟩, True.intro⟩, step109420⟩, True.intro⟩, step109421⟩, True.intro⟩, step109422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109423 : Forces 17 181 16 [1,3,0,0,0,14,8,12,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step109424 : Forces 17 181 16 [1,3,15,0,0,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step138113 : Forces 17 181 17 [1,3,0,15,0,14,8,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138114 : Forces 17 181 17 [1,3,16,15,0,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step162040 : Forces 17 181 18 [1,3,0,15,16,14,8,12,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162041 : Forces 17 181 18 [1,3,17,15,16,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162042 : Forces 17 181 18 [1,3,0,15,16,14,8,12,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step173833 : Forces 17 181 19 [1,3,0,15,16,14,8,12,0,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173834 : Forces 17 181 19 [1,3,18,15,16,14,8,12,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step173835 : Forces 17 181 19 [1,3,0,15,16,14,8,12,18,9,17,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step173836 : Forces 17 181 19 [1,3,0,15,16,14,8,12,0,9,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162043 : Forces 17 181 18 [1,3,0,15,16,14,8,12,0,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162044 : Forces 17 181 18 [1,3,0,15,16,14,8,12,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138115 : Forces 17 181 17 [1,3,0,15,16,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162042⟩, True.intro⟩, step162043⟩, True.intro⟩, step162044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138116 : Forces 17 181 17 [1,3,0,15,0,14,8,12,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835874c5a862d22d682239482c518828c2),(588,p 0x213dac3262d42d691e314824418820c2),(1177,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step162045 : Forces 17 181 18 [1,3,0,15,0,14,8,12,0,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162046 : Forces 17 181 18 [1,3,17,15,0,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173837 : Forces 17 181 19 [1,3,0,15,17,14,8,12,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173838 : Forces 17 181 19 [1,3,18,15,17,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step173839 : Forces 17 181 19 [1,3,0,15,17,14,8,12,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step173840 : Forces 17 181 19 [1,3,0,15,17,14,8,12,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162047 : Forces 17 181 18 [1,3,0,15,17,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162048 : Forces 17 181 18 [1,3,0,15,0,14,8,12,17,9,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162049 : Forces 17 181 18 [1,3,0,15,0,14,8,12,0,9,16,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step138117 : Forces 17 181 17 [1,3,0,15,0,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162046⟩, True.intro⟩, step162047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138118 : Forces 17 181 17 [1,3,0,15,0,14,8,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109425 : Forces 17 181 16 [1,3,0,15,0,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138114⟩, True.intro⟩, step138115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138116⟩, True.intro⟩, step138117⟩, True.intro⟩, step138118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138119 : Forces 17 181 17 [1,3,0,0,15,14,8,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138120 : Forces 17 181 17 [1,3,16,0,15,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step162050 : Forces 17 181 18 [1,3,0,16,15,14,8,12,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162051 : Forces 17 181 18 [1,3,17,16,15,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162052 : Forces 17 181 18 [1,3,0,16,15,14,8,12,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step173841 : Forces 17 181 19 [1,3,0,16,15,14,8,12,0,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173842 : Forces 17 181 19 [1,3,18,16,15,14,8,12,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 34 ?_
  decide +kernel

theorem step173843 : Forces 17 181 19 [1,3,0,16,15,14,8,12,18,9,17,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step173844 : Forces 17 181 19 [1,3,0,16,15,14,8,12,0,9,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162053 : Forces 17 181 18 [1,3,0,16,15,14,8,12,0,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162054 : Forces 17 181 18 [1,3,0,16,15,14,8,12,0,9,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab519312816938a4984a4a34618830c2),(4,p 0x84d5a8c96940b49c524c34618830c2),(12,p 0x74d5a8c96940a49c4a4c34518828c2),(8,p 0x3262d45ca4a04a4e24418820c2),(4,p 0x64b5a852521c318818c2),(2,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step138121 : Forces 17 181 17 [1,3,0,16,15,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162052⟩, True.intro⟩, step162053⟩, True.intro⟩, step162054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138122 : Forces 17 181 17 [1,3,0,0,15,14,8,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step162055 : Forces 17 181 18 [1,3,0,0,15,14,8,12,0,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step162056 : Forces 17 181 18 [1,3,17,0,15,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step173845 : Forces 17 181 19 [1,3,0,17,15,14,8,12,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173846 : Forces 17 181 19 [1,3,18,17,15,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 35 ?_
  decide +kernel

theorem step177167 : Forces 17 181 20 [1,3,0,17,15,14,8,12,18,9,16,10,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177168 : Forces 17 181 20 [1,3,19,17,15,14,8,12,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 2 6 7 12 65 ?_
  decide +kernel

theorem step177169 : Forces 17 181 20 [1,3,0,17,15,14,8,12,18,9,16,10,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step173847 : Forces 17 181 19 [1,3,0,17,15,14,8,12,18,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173848 : Forces 17 181 19 [1,3,0,17,15,14,8,12,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162057 : Forces 17 181 18 [1,3,0,17,15,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162058 : Forces 17 181 18 [1,3,0,0,15,14,8,12,17,9,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162059 : Forces 17 181 18 [1,3,0,0,15,14,8,12,0,9,16,10,17,6,5,2] [] Required := by
  refine collision 4 8 10 14 49 ?_
  decide +kernel

theorem step138123 : Forces 17 181 17 [1,3,0,0,15,14,8,12,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162056⟩, step162057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138124 : Forces 17 181 17 [1,3,0,0,15,14,8,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109426 : Forces 17 181 16 [1,3,0,0,15,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138120⟩, step138121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138122⟩, True.intro⟩, step138123⟩, True.intro⟩, step138124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109427 : Forces 17 181 16 [1,3,0,0,0,14,8,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42735864c5a85ad23cb24418820c2),(1666,p 0x2d6b162108)] ?_
  decide +kernel

theorem step109428 : Forces 17 181 16 [1,3,0,0,0,14,8,12,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step109429 : Forces 17 181 16 [1,3,0,0,0,14,8,12,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88350 : Forces 17 181 15 [1,3,0,0,0,14,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109424⟩, step109425⟩, step109426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109427⟩, True.intro⟩, step109428⟩, True.intro⟩, step109429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88351 : Forces 17 181 15 [1,3,0,0,0,0,8,12,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42835874c5a862d22d6816b39544f2c518828c2),(666,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step88352 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x42835841ab1cd519312816939545134518828c2),(2,p 0x4283583dab1ad5192d2814939344f2c518828c2),(2,p 0x35ad12948f2c91c318818c2),(5,p 0x25291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step88353 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,9,0,10,14,6,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step71422 : Forces 17 181 14 [1,3,0,0,0,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88347⟩, step88348⟩, step88349⟩, step88350⟩, True.intro⟩, True.intro⟩, step88351⟩, True.intro⟩, step88352⟩, True.intro⟩, step88353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52735 : Forces 17 181 13 [1,3,0,0,0,0,8,12,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71422
  decide +kernel

theorem step88354 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88355 : Forces 17 181 15 [1,3,14,0,0,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884206962108)] ?_
  decide +kernel

theorem step88356 : Forces 17 181 15 [1,3,0,14,0,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step109430 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step109431 : Forces 17 181 16 [1,3,15,0,14,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step109432 : Forces 17 181 16 [1,3,0,15,14,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step138125 : Forces 17 181 17 [1,3,0,0,14,15,8,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138126 : Forces 17 181 17 [1,3,16,0,14,15,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step138127 : Forces 17 181 17 [1,3,0,16,14,15,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(370,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step138128 : Forces 17 181 17 [1,3,0,0,14,15,8,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step138129 : Forces 17 181 17 [1,3,0,0,14,15,8,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step138130 : Forces 17 181 17 [1,3,0,0,14,15,8,0,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109433 : Forces 17 181 16 [1,3,0,0,14,15,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138126⟩, step138127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138128⟩, True.intro⟩, True.intro⟩, step138129⟩, True.intro⟩, step138130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109434 : Forces 17 181 16 [1,3,0,0,14,0,8,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step138131 : Forces 17 181 17 [1,3,0,0,14,0,8,0,12,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step138132 : Forces 17 181 17 [1,3,16,0,14,0,8,0,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step138133 : Forces 17 181 17 [1,3,0,16,14,0,8,0,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x42835839ab2e520e4c831439882c518828c2),(527,p 0x42835835ab2e520e44731439882c518828c2),(526,p 0x10840631818c6)] ?_
  decide +kernel

theorem step138134 : Forces 17 181 17 [1,3,0,0,14,16,8,0,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138135 : Forces 17 181 17 [1,3,0,0,14,0,8,16,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138136 : Forces 17 181 17 [1,3,0,0,14,0,8,0,12,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step109435 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138132⟩, step138133⟩, True.intro⟩, step138134⟩, True.intro⟩, step138135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109436 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,9,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step88357 : Forces 17 181 15 [1,3,0,0,14,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109431⟩, step109432⟩, True.intro⟩, step109433⟩, True.intro⟩, step109434⟩, True.intro⟩, True.intro⟩, step109435⟩, True.intro⟩, step109436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109437 : Forces 17 181 16 [1,3,0,0,0,14,8,0,12,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step109438 : Forces 17 181 16 [1,3,15,0,0,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step138137 : Forces 17 181 17 [1,3,0,15,0,14,8,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step138138 : Forces 17 181 17 [1,3,16,15,0,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(870,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(434,p 0x2135ac3262d42d692a4a0e21061e2948),(435,p 0x16b588420294a)] ?_
  decide +kernel

theorem step138139 : Forces 17 181 17 [1,3,0,15,16,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step138140 : Forces 17 181 17 [1,3,0,15,0,14,8,16,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835874c5a862d22d682239482c518828c2),(588,p 0x213dac3262d42d691e314824418820c2),(1177,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step162060 : Forces 17 181 18 [1,3,0,15,0,14,8,0,12,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162061 : Forces 17 181 18 [1,3,17,15,0,14,8,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173849 : Forces 17 181 19 [1,3,0,15,17,14,8,0,12,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173850 : Forces 17 181 19 [1,3,18,15,17,14,8,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step173851 : Forces 17 181 19 [1,3,0,15,17,14,8,18,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173852 : Forces 17 181 19 [1,3,0,15,17,14,8,0,12,9,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162062 : Forces 17 181 18 [1,3,0,15,17,14,8,0,12,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162063 : Forces 17 181 18 [1,3,0,15,0,14,8,17,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162064 : Forces 17 181 18 [1,3,0,15,0,14,8,0,12,9,16,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step138141 : Forces 17 181 17 [1,3,0,15,0,14,8,0,12,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162061⟩, True.intro⟩, step162062⟩, True.intro⟩, True.intro⟩, step162063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138142 : Forces 17 181 17 [1,3,0,15,0,14,8,0,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109439 : Forces 17 181 16 [1,3,0,15,0,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138138⟩, True.intro⟩, step138139⟩, True.intro⟩, True.intro⟩, step138140⟩, True.intro⟩, True.intro⟩, step138141⟩, True.intro⟩, step138142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138143 : Forces 17 181 17 [1,3,0,0,15,14,8,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138144 : Forces 17 181 17 [1,3,16,0,15,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step162065 : Forces 17 181 18 [1,3,0,16,15,14,8,0,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step162066 : Forces 17 181 18 [1,3,17,16,15,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step162067 : Forces 17 181 18 [1,3,0,16,15,14,8,17,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step173853 : Forces 17 181 19 [1,3,0,16,15,14,8,0,12,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173854 : Forces 17 181 19 [1,3,18,16,15,14,8,0,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 38 ?_
  decide +kernel

theorem step173855 : Forces 17 181 19 [1,3,0,16,15,14,8,18,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step173856 : Forces 17 181 19 [1,3,0,16,15,14,8,0,12,9,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162068 : Forces 17 181 18 [1,3,0,16,15,14,8,0,12,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162069 : Forces 17 181 18 [1,3,0,16,15,14,8,0,12,9,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x109ab50c5a4b96838a418420a34618830c2),(12,p 0xe9ab50c5a4b948389418420a34518828c2),(8,p 0x64c5a85ad254941c420c24418820c2),(4,p 0x192d6a22420e1c318818c2),(2,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step138145 : Forces 17 181 17 [1,3,0,16,15,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162067⟩, True.intro⟩, True.intro⟩, step162068⟩, True.intro⟩, step162069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138146 : Forces 17 181 17 [1,3,0,0,15,14,8,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step138147 : Forces 17 181 17 [1,3,0,0,15,14,8,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step138148 : Forces 17 181 17 [1,3,0,0,15,14,8,0,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109440 : Forces 17 181 16 [1,3,0,0,15,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138144⟩, step138145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138146⟩, True.intro⟩, True.intro⟩, step138147⟩, True.intro⟩, step138148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109441 : Forces 17 181 16 [1,3,0,0,0,14,8,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42735864c5a85ad23cb24418820c2),(1666,p 0x2d6b162108)] ?_
  decide +kernel

theorem step109442 : Forces 17 181 16 [1,3,0,0,0,14,8,0,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 10003 [(247,p 0x2141ac20d5906a8735264c41c5a0c5513c718838c2),(494,p 0x8506b06b5654a41c420c3cd24418820c2),(987,p 0x35ad22420e2c91c318818c2),(124,p 0xd6b442102c91c318818c2),(1728,p 0x162108)] ?_
  decide +kernel

theorem step109443 : Forces 17 181 16 [1,3,0,0,0,14,8,0,12,9,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step88358 : Forces 17 181 15 [1,3,0,0,0,14,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109438⟩, step109439⟩, step109440⟩, True.intro⟩, True.intro⟩, step109441⟩, True.intro⟩, True.intro⟩, step109442⟩, True.intro⟩, step109443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88359 : Forces 17 181 15 [1,3,0,0,0,0,8,14,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42835874c5a862d22d6816b39544f2c518828c2),(666,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step88360 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,9,14,10,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac1ed58d6a8b94839344f2c518828c2),(769,p 0xd6b4890838f2c91c318818c2),(770,p 0x21081a59218c6),(769,p 0x6962108)] ?_
  decide +kernel

theorem step88361 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,9,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c9683954cf34618830c2),(4,p 0x109ab50c5a4b96839544f34618830c2),(12,p 0xe9ab50c5a4b94839344f34518828c2),(8,p 0xc98b50b5a4a9283913cb24418820c2),(4,p 0x64b5a8890838f3491c318818c2),(2,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71423 : Forces 17 181 14 [1,3,0,0,0,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88355⟩, step88356⟩, step88357⟩, step88358⟩, True.intro⟩, step88359⟩, True.intro⟩, True.intro⟩, step88360⟩, True.intro⟩, step88361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52736 : Forces 17 181 13 [1,3,0,0,0,0,8,0,12,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71423
  decide +kernel

theorem step52737 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,9,12,10,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step52738 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,9,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11762 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,9,0,0,10,6,5,2] [] Required := by
  refine priced 10005 [(65,p 0x861416a36b9683975533c618830c2),(645,p 0x85d356a32b94839344f34518828c2),(322,p 0x6d9316a2ea9283913cb24418820c2),(65,p 0x6d92d6a2a890838f3491c318818c2),(129,p 0x6592d6a2a890838f3491c318818c2),(64,p 0x6572d6a2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step11763 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,0,9,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2c9683954cf34618830c2),(4,p 0x2185062cdb2b96839544f34618830c2),(12,p 0x2184e62cdb2b94839344f34518828c2),(8,p 0x216cc62ccaea9283913cb24418820c2),(4,p 0x1b64c62cbaa890838f3491c318818c2),(2,p 0x1b318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11764 : Forces 17 181 11 [1,3,10,0,0,0,8,0,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step52739 : Forces 17 181 13 [1,3,0,10,0,0,8,0,0,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41caa6394834618830c2),(4,p 0x10c283166d95cb41caa2394834618830c2),(12,p 0x10c273166d95ca41c9a2394834518828c2),(8,p 0x10b6631665754941c89e294824418820c2),(4,p 0x36c98c59755121071e314a1c318818c2),(2,p 0x36631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step52740 : Forces 17 181 13 [1,3,12,10,0,0,8,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x861418b3adb25a0e55320a41051872883942),(114,p 0x861418b36db25a0e5531ca40e51872883942),(18,p 0x861418b36cb25a0e5531ca40e51872883942),(246,p 0x861398b36cae520e55118a40c51862883142),(13,p 0x861398b36cae520e4d118a40c51852882942),(42,p 0x85d358b32bae4a0e44f18a40a51852882942),(464,p 0x2174d62ccaea9283913c52902946),(41,p 0x216cd62ccaea9283913c52902946),(5,p 0x1d6cc62ccaa990838f3452902946),(36,p 0x1b6cc62ccaa990838f3452902946),(5,p 0x1b6cc62cbaa990838f3452902946),(39,p 0x1b64c62cbaa990838f3452902946),(4,p 0x36c98c59755321071e314a),(41,p 0x36c98c59755321071e294a),(91,p 0x36c98c5974d121071a294a),(5,p 0x36c98c5954d121071a294a),(986,p 0x36631855321081a294a),(135,p 0x18c6154c8420318c)] ?_
  decide +kernel

theorem step52741 : Forces 17 181 13 [1,3,0,10,12,0,8,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(22,p 0x861418b42db2620e54931441883c718838c2),(22,p 0x861418b42db25a0e54931441883c718838c2),(23,p 0x861418b3acb25a0e54931441883c718838c2),(66,p 0x861418b3acae5a0e4c831441883c718838c2),(711,p 0x861398b32cae520e4c831439882c518828c2),(178,p 0x85b318b32baa4a0e44731439882c518828c2),(89,p 0x63185494a4318c)] ?_
  decide +kernel

end Pure17L181
